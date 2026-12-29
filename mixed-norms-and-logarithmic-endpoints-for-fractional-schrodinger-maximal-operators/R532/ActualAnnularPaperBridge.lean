module
public import R532.ActualAnnularFractionalUnconditional
public import R532.ActualAnnularWeakDistribution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Metric FourierTransform
open R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

/-- Original unrestricted angular Fourier evolution on the plane. Only
the stipulated angular frequency support is used in the theorem. -/
def paperAnnularEvolution (φ:ℝ→ℝ)(g:LinePacket)(z:Plane):ℂ:=
  angularEvolution φ (fun _=>1) g z

def paperAnnularSupport (g:LinePacket):Prop:=
  ∀ξ∉Icc (-1:ℝ) 1,angularFourier g ξ=0

/-- Global measurability outside the original phase interval is not an
additional assumption: replace it by zero outside that open interval. -/
def paperAnnularPhase (φ:ℝ→ℝ):ℝ→ℝ:=phaseDomain.indicator φ

theorem paperAnnularPhase_eq_nhds (φ:ℝ→ℝ){x:ℝ}(hx:x∈phaseDomain):
    paperAnnularPhase φ=ᶠ[𝓝 x] φ:=by
  filter_upwards [phaseDomain_open.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

theorem paperAnnularPhase_measurable {φ:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain):
    Measurable (paperAnnularPhase φ):=by
  unfold paperAnnularPhase
  exact hf.continuousOn.measurable_piecewise continuous_zero.continuousOn phaseDomain_open.measurableSet

theorem paperAnnularPhase_class {C:ℕ→ℝ}{c:ℝ}{φ:ℝ→ℝ}(hφ:ActualCFJLZPhaseClass C c φ):
    ActualCFJLZPhaseClass C c (paperAnnularPhase φ):=by
  refine ⟨hφ.smooth.congr (fun x hx=>indicator_of_mem hx _),?_,?_⟩
  · intro j x hx
    rw [(paperAnnularPhase_eq_nhds φ hx).iteratedDeriv_eq]
    exact hφ.bounds j x hx
  · intro x hx
    rw [(paperAnnularPhase_eq_nhds φ hx).iteratedDeriv_eq]
    exact hφ.nondegenerate x hx

theorem paperAnnularPhase_compatible {E:Set ℝ}(G:AnnularGraph E){φ:ℝ→ℝ}
    (hComp:G.phaseCompatible φ):G.phaseCompatible (paperAnnularPhase φ):=by
  refine ⟨hComp.1,?_⟩
  intro ξ hξ
  rw [(paperAnnularPhase_eq_nhds φ hξ).deriv_eq]
  exact hComp.2 ξ hξ

theorem paperAnnularEvolution_phase (φ:ℝ→ℝ){g:LinePacket}(hg:paperAnnularSupport g)(z:Plane):
    paperAnnularEvolution (paperAnnularPhase φ) g z=paperAnnularEvolution φ g z:=by
  unfold paperAnnularEvolution angularEvolution actualPhaseEvolution
  apply integral_congr_ae
  exact ae_of_all _ (fun ξ=>by
    by_cases hx:ξ∈Icc (-1:ℝ) 1
    · have hξ:ξ∈phaseDomain:=by exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
      unfold physicalPhaseDensity paperAnnularPhase
      dsimp only
      rw [indicator_of_mem hξ]
    · simp [physicalPhaseDensity,hg ξ hx])

theorem paperAnnularEvolution_measurable {φ:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    {g:LinePacket}(hg:paperAnnularSupport g):Measurable (paperAnnularEvolution φ g):=by
  have he:paperAnnularEvolution (paperAnnularPhase φ) g=paperAnnularEvolution φ g:=funext (paperAnnularEvolution_phase φ hg)
  rw [←he]
  unfold paperAnnularEvolution angularEvolution
  have hFg:angularFourier (g:ℝ→ℂ)=actualEndpointFourier g:=funext (angularFourier_endpoint_eq g)
  have hF:Measurable (angularFourier g):=by rw [hFg];exact (actualEndpointFourier_continuous g).measurable
  have hI:Integrable (angularFourier g):=by rw [hFg];exact actualEndpointFourier_integrable g
  exact (actualPhaseEvolution_continuous (paperAnnularPhase φ) (angularFourier g)
    (paperAnnularPhase_measurable hf) hF hI (fun _=>1) measurable_const (D:=1) (by norm_num) (by simp)).measurable

def paperAnnularBump:ContDiffBump (0:ℝ):=⟨1,9/8,by norm_num,by norm_num⟩
def paperAnnularCutoff (ξ:ℝ):ℂ:=(paperAnnularBump ξ:ℂ)

theorem paperAnnularCutoff_smooth:ContDiff ℝ ∞ paperAnnularCutoff:=
  Complex.ofRealCLM.contDiff.comp paperAnnularBump.contDiff

theorem paperAnnularCutoff_one {ξ:ℝ}(hξ:ξ∈Icc (-1:ℝ) 1):paperAnnularCutoff ξ=1:=by
  unfold paperAnnularCutoff
  rw [paperAnnularBump.one_of_mem_closedBall (by
    change dist ξ 0≤1
    rw [Real.dist_eq,sub_zero]
    exact abs_le.mpr hξ),Complex.ofReal_one]

theorem paperAnnularCutoff_zero {ξ:ℝ}(hξ:ξ∉Icc (-(9/8):ℝ) (9/8)):paperAnnularCutoff ξ=0:=by
  unfold paperAnnularCutoff
  have h:9/8≤dist ξ 0:=by
    rw [Real.dist_eq,sub_zero]
    exact (lt_of_not_ge (fun hh=>hξ (abs_le.mp hh))).le
  rw [paperAnnularBump.zero_of_le_dist h,Complex.ofReal_zero]

theorem paperAnnularCutoff_norm (ξ:ℝ):‖paperAnnularCutoff ξ‖≤1:=by
  unfold paperAnnularCutoff
  rw [Complex.norm_real,Real.norm_of_nonneg paperAnnularBump.nonneg]
  exact paperAnnularBump.le_one

def paperAnnularInput (g:LinePacket):LineL2:=(fractionalNormalizedPacket g 1 zero_lt_one).toLp 2

theorem paperAnnularInput_memLp (g:LinePacket){p:ℝ}(hp:0<p):
    MemLp (paperAnnularInput g:ℝ→ℂ) (ENNReal.ofReal p):=
  fractionalNormalizedPacket_memLp g 1 p zero_lt_one hp

theorem paperAnnularInput_fourier (g:LinePacket):
    (𝓕 (paperAnnularInput g):LineL2)=ᵐ[volume] angularFourier g:=by
  unfold paperAnnularInput
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (fractionalNormalizedPacket g 1 zero_lt_one))
    (by norm_num:(2:ℝ≥0∞)≠0) volume] with ξ hξ
  rw [hξ,fractionalNormalizedPacket_fourier,Complex.ofReal_one,one_mul,one_mul]

theorem paperAnnularInput_mass (g:LinePacket)(p:ℝ):
    physicalPMass p (paperAnnularInput g)=(2*Real.pi)^(p-1)*(∫x,‖g x‖^p):=by
  simpa only [paperAnnularInput,mul_one] using fractionalNormalizedPacket_mass g 1 p zero_lt_one

theorem paperAnnularInput_cutoff {g:LinePacket}(hg:paperAnnularSupport g):
    physicalFrequencyCutoff (paperAnnularInput g) paperAnnularCutoff=ᵐ[volume] angularFourier g:=by
  filter_upwards [paperAnnularInput_fourier g] with ξ hξ
  unfold physicalFrequencyCutoff
  rw [hξ]
  by_cases hh:ξ∈Icc (-1:ℝ) 1
  · rw [paperAnnularCutoff_one hh,one_mul]
  · rw [hg ξ hh,mul_zero]

theorem paperAnnularForward_eq {E:Set ℝ}(G:AnnularGraph E)(φ:ℝ→ℝ){g:LinePacket}
    (hg:paperAnnularSupport g)(u:ℝ):
    physicalForward (paperAnnularPhase φ) G paperAnnularCutoff (paperAnnularInput g) u=
      paperAnnularEvolution φ g (G.planeMap u):=by
  unfold physicalForward
  rw [actualPhaseEvolution_congr _ _ _ (paperAnnularInput_cutoff hg)]
  exact paperAnnularEvolution_phase φ hg _

def paperAnnularMeasure {E:Set ℝ}(G:AnnularGraph E):Measure Plane:=
  Measure.map G.planeMap (volume.restrict E)

theorem paperAnnularMeasure_superlevel {E:Set ℝ}(G:AnnularGraph E){φ:ℝ→ℝ}
    (hf:ContDiffOn ℝ ∞ φ phaseDomain){g:LinePacket}(hg:paperAnnularSupport g)(t:ℝ):
    paperAnnularMeasure G {z|t<‖paperAnnularEvolution φ g z‖}=
      volume (E∩{u|t<‖paperAnnularEvolution φ g (G.planeMap u)‖}):=by
  let S:={z:Plane|t<‖paperAnnularEvolution φ g z‖}
  have hS:MeasurableSet S:=measurableSet_lt measurable_const (paperAnnularEvolution_measurable hf hg).norm
  unfold paperAnnularMeasure
  rw [Measure.map_apply G.planeMap_measurable hS,Measure.restrict_apply (G.planeMap_measurable hS),inter_comm]
  rfl

end
end R532
