module
public import Mathlib
public import R532.ActualAnnularFractionalUnconditional
public import R532.ActualAnnularPaperOriginal
public import R532.ActualAnnularPaperRelativeGraph
public import R532.ActualBlowupLogFinal
public import R532.ActualDeletionLebesgue
public import R532.ActualFractionalStationaryAllTime
public import R532.ActualFractionalUniformCompact
public import R532.ActualGlidingTruncatedDistribution
public import R532.ActualGlidingTruncatedTheorem
public import R532.ActualKernelAwayEnvelope
public import R532.ActualKernelLemma21
public import R532.ActualKernelNearEnvelope
public import R532.ActualKernelSmoothCutoff
public import R532.ActualKernelTruncatedAway
public import R532.ActualKernelTruncationLimit
public import R532.ActualMainCriticalClassify
public import R532.ActualMainMixedLiteral
public import R532.ActualMainSingularClassify
public import R532.ActualMainTimeSupremum
public import R532.ActualMainUnconditional
public import R532.ActualMainWeakDistribution
public import R532.ActualMainWeightedStatement
public import R532.ActualTheorem42
public import R532.CubicStoppingBorderline
public import R532.CubicStoppingDivergence
public import R532.Gliding.Finish
public import R532.Gliding.FirstEndpointFinal
public import R532.Gliding.ShortTimeEndpointLiteral
public import R532.Gliding.ShortTimeLiteralNorms
public import R532.MixedNecessityAllLocal
public import R532.MixedNecessityGlobalFinal
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Finset Function Metric FourierTransform
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap BigOperators Interval InnerProductSpace Asymptotics
set_option maxHeartbeats 3000000
namespace R532Statement.CFJLZSelection

abbrev Plane := ℝ×ℝ

abbrev LinePacket:=SchwartzMap ℝ ℂ

def phaseDomain:Set ℝ:=Ioo (-3) 3

structure ActualCFJLZPhaseClass (C:ℕ → ℝ)(c:ℝ)(φ:ℝ → ℝ):Prop where
  smooth:ContDiffOn ℝ ∞ φ phaseDomain
  bounds:∀j x,x ∈ phaseDomain → |iteratedDeriv j φ x| ≤ C j
  nondegenerate:∀x ∈ phaseDomain,c ≤ |iteratedDeriv 2 φ x|

def physicalPhaseDensity (φ:ℝ → ℝ)(h:ℝ → ℂ)(z:Plane)(ξ:ℝ):ℂ :=
  Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))*h ξ/(2*(Real.pi:ℂ))

def actualPhaseEvolution (φ:ℝ → ℝ)(h:ℝ → ℂ)(m:ℝ → ℂ)(z:Plane):ℂ:=
  ∫ξ,m ξ*physicalPhaseDensity φ h z ξ

end R532Statement.CFJLZSelection

namespace R532Statement

open CFJLZSelection

def actualJapanese (x:ℝ):ℝ:=Real.sqrt (1+x^2)

def actualLogStep (x:ℝ):ℝ:=Real.log (Real.exp 1+x)

def actualLogLevel (j:ℕ)(x:ℝ):ℝ:=Nat.rec (actualJapanese x) (fun _ a=>actualLogStep a) j

def actualLogWeight (γ κ τ x:ℝ):ℝ:=
  (actualLogLevel 1 x)^γ*(actualLogLevel 2 x)^κ*(actualLogLevel 3 x)^τ

def actualPhaseExp (f:ℝ→ℝ)(x:ℝ):ℂ:=Complex.exp ((f x:ℂ)*Complex.I)

def actualFractionalPhysicalRayIntegrand (α δ s γ κ τ t x ξ:ℝ):ℂ:=
  (((actualJapanese ξ)^(-s)/actualLogWeight γ κ τ ξ:ℝ):ℂ)*
    actualPhaseExp (fun y=>δ*x*y+t*|y|^α) ξ

def actualImproperPositiveRay (g:ℝ→ℂ):ℂ:=limUnder atTop (fun R:ℝ=>∫y in 0..R,g y)

def actualFractionalKernel (α s γ κ τ t x:ℝ):ℂ:=
  (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x)+
    actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t x))/(2*(Real.pi:ℂ))

def actualKernelKappa (α s:ℝ):ℝ:=max (1-s) ((1-s-α/2)/(1-α))

def actualSmoothTruncatedKernel (χ:ℝ→ℝ)(S M α s γ κ τ t r:ℝ):ℂ:=
  (∫ξ in -(M*S)..M*S,(χ (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r ξ)/
    (2*(Real.pi:ℂ))

def actualStarFrequency (α t r:ℝ):ℝ:=(α*t/r)^(1/(1-α))

def actualFractionalStationaryMain (α s γ κ τ t r:ℝ):ℂ:=
  let N:=actualStarFrequency α t r
  let lam:=t*N^α
  Complex.exp (((-Real.pi/4+(1-α)*lam:ℝ):ℂ)*Complex.I)/
    (Real.sqrt (2*Real.pi*α*(1-α)*t):ℂ)*
    ((N^(1-s-α/2)/actualLogWeight γ κ τ N:ℝ):ℂ)

def actualEndpointFourier (f:SchwartzMap ℝ ℂ)(ξ:ℝ):ℂ:=
  (𝓕 f) (ξ/(2*Real.pi))

def actualEndpointMultiplier (α s γ κ τ t x:ℝ)(f:SchwartzMap ℝ ℂ):ℂ:=
  (∫ξ:ℝ,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ*actualEndpointFourier f ξ)/(2*(Real.pi:ℂ))

def actualEndpointTime (t:ℝ):ℝ:=max (-1) (min 1 t)

def actualEndpointMaximal (α s γ κ τ:ℝ)(f:SchwartzMap ℝ ℂ)(x:ℝ):ℝ≥0∞:=
  ⨆ t:ℚ, ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime (t:ℝ)) x f‖

abbrev GlideL2:=Lp ℂ 2 (volume:Measure ℝ)

abbrev GlideSchwartz:=SchwartzMap ℝ ℂ

def actualMixedWeakBound (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C∧∀f:SchwartzMap ℝ ℂ,∀E:Set ℝ,MeasurableSet E→E⊆U→
    0<volume E→volume E<⊤→∀ell:ℝ,0<ell→
    (∀ᵐ x∂volume.restrict E,ENNReal.ofReal ell≤actualEndpointMaximal α s γ κ τ f x)→
    ENNReal.ofReal ell*(volume E)^((1/q).toReal)≤ENNReal.ofReal C*eLpNorm f p volume

def actualMixedD (p q:ℝ≥0∞):ℝ:=(1/p).toReal-(1/q).toReal

def actualMixedP (α:ℝ)(p q:ℝ≥0∞):ℝ:=(1-α/2)*(1/p).toReal-(1-α)*(1/q).toReal

def actualMixedF (α:ℝ)(p q:ℝ≥0∞):ℝ:=α/2+(1-α)*(1/p).toReal-(1/q).toReal

def actualMixedCriticalOrder (α:ℝ)(p q:ℝ≥0∞):ℝ:=max (actualMixedD p q) (max (actualMixedP α p q) (actualMixedF α p q))

def mainPaperStrongBound (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C ∧ ∀g:GlideSchwartz,eLpNorm (actualEndpointMaximal α s γ κ τ g) q (volume.restrict U)≤ENNReal.ofReal C*eLpNorm g p volume

def LocalMixedPureRange (α s:ℝ)(p q:ℝ≥0∞):Prop:=
  (3 < q → α*(1/2-(1/q).toReal) ≤ s) ∧
  (q ≤ 3 → p < 3 → α/2*(1/p).toReal ≤ s) ∧
  (q ≤ 3 → 3 ≤ p → α/6 < s)

def actualTail {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(t:ℝ):ℝ≥0∞:=
  μ {x|t<‖f x‖}

def actualQuantile {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(a:ℝ):ℝ:=
  sInf {t:ℝ|0≤t∧actualTail μ f t≤ENNReal.ofReal a}

def actualCrossingOutputInv(p:ℝ):ℝ:=(1-1/p)/2

def actualLorentzPower {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(p:ℝ):ℝ≥0∞:=
  ∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(actualCrossingOutputInv p)*actualQuantile μ f t)^p*(ENNReal.ofReal t)⁻¹

def actualBlowupNorm (α s γ:ℝ)(U:Set ℝ)(p:Bool):ℝ≥0∞:=
  if p then sInf {C:ℝ≥0∞|∀f:SchwartzMap ℝ ℂ,∀ᵐ x∂volume.restrict U,
    actualEndpointMaximal α s γ 0 0 f x≤C*eLpNorm f ∞ volume}
  else sInf {C:ℝ≥0∞|∀f:SchwartzMap ℝ ℂ,
    (∫⁻x,actualEndpointMaximal α s γ 0 0 f x∂volume.restrict U)≤C*eLpNorm f 1 volume}

def angularFourier (f:ℝ→ℂ)(ξ:ℝ):ℂ:=
  ∫x,Complex.exp (↑(-x*ξ)*Complex.I)*f x

def angularEvolution (φ:ℝ→ℝ)(χ f:ℝ→ℂ)(z:Plane):ℂ:=
  actualPhaseEvolution φ (angularFourier f) χ z

structure AnnularGraph (E:Set ℝ) where
  X : ℝ→ℝ
  T : ℝ→ℝ
  a : ℝ
  b : ℝ
  W : ℝ
  R : ℝ
  hX : Measurable X
  hT : Measurable T
  hW : 1≤W
  ha : |a|≤W
  hb : |b|≤W
  hR : 1≤R
  hTime : ∀w∈E,|T w|≤R
  hGraph : ∀w∈E,w=a*X w+b*T w

def AnnularExponent (p q:ℝ):Prop:=(2≤p∧p<3∧q=2*p/(p-1))∨(p=3∧3<q)

def FractionalAnnularSupport (χ:ℝ→ℂ):Prop:=∀ξ,¬(1/2≤|ξ|∧|ξ|≤2)→χ ξ=0

def actualPhysicalAnnularOperator (α N:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(g:LinePacket)(x:ℝ):ℂ:=
  (∫ξ,χ (ξ/N)*Complex.exp (Complex.I*((x*ξ+T x*|ξ|^α:ℝ):ℂ))*actualEndpointFourier g ξ)/(2*(Real.pi:ℂ))

def paperAnnularEvolution (φ:ℝ→ℝ)(g:LinePacket)(z:Plane):ℂ:=
  angularEvolution φ (fun _=>1) g z

def paperAnnularSupport (g:LinePacket):Prop:=
  ∀ξ∉Icc (-1:ℝ) 1,angularFourier g ξ=0

def paperAnnularPNorm (p:ℝ)(g:LinePacket):ℝ:=(∫x,‖g x‖^p)^(1/p)

end R532Statement

namespace R532Statement.AnnularGraph

open R532Statement.CFJLZSelection
variable {E:Set ℝ}

def phaseCompatible (G:AnnularGraph E)(φ:ℝ→ℝ):Prop:=
  |G.a|≤1∧∀ξ∈phaseDomain,|G.b-G.a*deriv φ ξ|≤G.W

def planeMap (G:AnnularGraph E):ℝ→Plane:=fun u=>(G.X u,G.T u)

end R532Statement.AnnularGraph

namespace R532Statement

open CFJLZSelection

def paperAnnularMeasure {E:Set ℝ}(G:AnnularGraph E):Measure Plane:=
  Measure.map G.planeMap (volume.restrict E)

def ActualSupportedTest (E:Set ℝ)(h:ℝ→ℂ):Prop:=
  Measurable h ∧ (∀x,‖h x‖≤1) ∧ ∀x∉E,h x=0

def actualTTstarPair (K:ℝ→ℝ→ℂ)(h:ℝ→ℂ)(x y:ℝ):ℝ:=
  (star (h x)*K x y*h y).re

abbrev ActualL2:=Lp ℂ 2 (volume:Measure ℝ)

abbrev ActualL2Operator:=ActualL2→L[ℂ]ActualL2

theorem actualSupportedTest_memLp {E:Set ℝ}{h:ℝ→ℂ}
    (hh:ActualSupportedTest E h)(hE:MeasurableSet E)(hV:volume E≠⊤):
    MemLp h 2 volume:=by
  let μ:=volume.restrict E
  haveI:IsFiniteMeasure μ:=⟨by simpa[μ] using hV.lt_top⟩
  have hLp:MemLp h 2 μ:=(memLp_const (1:ℝ)).mono' hh.1.aestronglyMeasurable
    (ae_of_all _ fun x=>by simpa using hh.2.1 x)
  have he:E.indicator h=h:=by
    funext x
    by_cases hx:x∈E
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hh.2.2 x hx]
  rw [←he,memLp_indicator_iff_restrict hE.nullMeasurableSet]
  exact hLp

def actualAdjointScale (B:ActualL2Operator)(N s s₀:ℝ)(h:ActualL2):ActualL2:=
  N^(s-s₀)•B.adjoint h

def ActualTTstarRepresentation (B:ActualL2Operator)(N s s₀:ℝ)(K:ℝ→ℝ→ℂ):Prop:=
  ∀ E (hE:MeasurableSet E)(hV:volume E≠⊤) h (hh:ActualSupportedTest E h),
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    (⟪actualAdjointScale B N s s₀ u,actualAdjointScale B N s s₀ u⟫_ℂ).re=
      ∫x in E,∫y in E,actualTTstarPair K h x y

def ActualEndpointAdjointBound (B:ActualL2Operator)(N s s₁ p₁ v₁ C:ℝ):Prop:=
  ∀ E (hE:MeasurableSet E)(hV0:volume E≠0)(hV:volume E≠⊤) h (hh:ActualSupportedTest E h),
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    eLpNorm' (actualAdjointScale B N s s₁ u:ℝ→ℂ) p₁ volume≤
      ENNReal.ofReal (C*(volume E).toReal^v₁)

def actualStationarySet (T:ℝ→ℝ)(a c C x:ℝ):Set ℝ:=
  {y|c*a*|y-x|≤|T y-T x|∧|T y-T x|≤C*a*|y-x|}

def actualPowerRow (x y:ℝ):ℝ:=(Real.sqrt |y-x|)⁻¹

def actualRemainderRow (N rho x y:ℝ):ℝ:=Real.sqrt N*(1+N*|y-x|)^(-(1+rho):ℝ)

def actualQuadraticEnvelope (T:ℝ→ℝ)(a c C N rho x y:ℝ):ℝ:=
  (actualStationarySet T a c C x).indicator (actualPowerRow x) y + actualRemainderRow N rho x y

def actualRemainderConstant (rho:ℝ):ℝ:=max 1 (2/(1-(1+rho)⁻¹))

structure ActualTimeFamily where
  B:ℕ→ActualL2Operator
  K:ℕ→ℝ→ℝ→ℂ
  T:ℝ→ℝ
  a:ℕ→ℝ
  c:ℝ
  C:ℝ
  rho:ℝ
  lam:ℝ
  M:ℝ
  C₁:ℝ
  p:ℝ
  p₁:ℝ
  θ:ℝ
  s:ℝ
  s₀:ℝ
  s₁:ℝ
  v₁:ℝ
  hT:Measurable T
  ha:∀j,0<a j
  hc:0<c
  hC:0<C
  hρ:0<rho
  hLam:1<lam
  hStep:∀j,lam*a j≤a (j+1)
  hM:0≤M
  hC₁:0≤C₁
  hp:1<p
  hp₁:0<p₁
  hθ:0<θ
  hθ1:θ<1
  hpRel:p⁻¹=θ/2+(1-θ)/p₁
  hs:s=θ*s₀+(1-θ)*s₁
  hv₁:0≤v₁
  kernel:∀j x y,x≠y→‖K j x y‖≤M*actualQuadraticEnvelope T (a j) c C ((2:ℝ)^j) rho x y
  repr:∀j,ActualTTstarRepresentation (B j) ((2:ℝ)^j) s s₀ (K j)
  endpoint:∀j,ActualEndpointAdjointBound (B j) ((2:ℝ)^j) s s₁ p₁ v₁ C₁

def actualDeletionScaleConstant (c C:ℝ):ℝ:=8*C/min c C

def actualDeletionBudget (c C lam:ℝ):ℝ:=(2+(Real.log (actualDeletionScaleConstant c C)+2)/Real.log lam)*(2+1/Real.log 2)

end R532Statement

namespace R532Statement.ActualTimeFamily

def v (F:ActualTimeFamily):ℝ:=F.θ*3/4+(1-F.θ)*F.v₁

def e (F:ActualTimeFamily):ℝ:=F.θ/4

def constant (F:ActualTimeFamily):ℝ:=
  max 1 ((Real.sqrt (F.M*(9+actualRemainderConstant F.rho)))^F.θ*F.C₁^(1-F.θ))

def adjointENorm (F:ActualTimeFamily)(u:ActualL2)(j:ℕ):ℝ≥0∞:=
  eLpNorm' ((F.B j).adjoint u:ℝ→ℂ) F.p volume

def badConstant (F:ActualTimeFamily):ℝ:=6/F.e+1

def deletionConstant (F:ActualTimeFamily):ℝ:=
  actualDeletionBudget F.c F.C F.lam*(1+3*Real.log 2/F.e)^2

def distributionConstant (F:ActualTimeFamily):ℝ:=
  F.badConstant+F.deletionConstant/(1/4:ℝ)^F.v⁻¹

def summationConstant (F:ActualTimeFamily):ℝ:=
  ∑'k:ℕ,F.distributionConstant*((k:ℝ)+1)^2*((1/2:ℝ)^(F.p-F.v⁻¹))^k

def adjointSumConstant (F:ActualTimeFamily):ℝ:=
  F.constant^F.p*F.summationConstant

def finiteOutput (F:ActualTimeFamily)(I:Finset ℕ)(g:ℕ→ActualL2):ActualL2:=
  ∑j∈I,F.B j (g j)

end R532Statement.ActualTimeFamily

namespace R532Statement

def ActualCrossingExponents (F:ActualTimeFamily)(p p₀:ℝ):Prop:=
  2<p∧p<p₀∧p₀<3∧F.p.HolderConjugate p∧F.p₁.HolderConjugate p₀∧
    F.v₁=1-actualCrossingOutputInv p₀

def glidePhase (α t η:ℝ):ℂ:=
  Complex.exp ((t*|2*Real.pi*η|^α:ℝ)*Complex.I)

theorem glidePhase_norm (α t η:ℝ):‖glidePhase α t η‖=1:=by
  rw [glidePhase,Complex.norm_exp]
  simp [Complex.mul_re]

theorem glidePhase_measurable (α t:ℝ):Measurable (glidePhase α t):=by
  unfold glidePhase
  fun_prop

theorem glidePhase_mul_memLp (α t:ℝ)(f:GlideL2):
    MemLp (fun η=>glidePhase α t η*f η) 2 volume:=by
  apply (Lp.memLp f).of_le_mul (c:=1)
  · exact ((glidePhase_measurable α t).mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  · exact ae_of_all _ (fun η=>by rw [norm_mul,glidePhase_norm])

def glidePhaseMul (α t:ℝ)(f:GlideL2):GlideL2:=
  (glidePhase_mul_memLp α t f).toLp _

theorem glidePhaseMul_ae (α t:ℝ)(f:GlideL2):
    (glidePhaseMul α t f:ℝ → ℂ)=ᵐ[volume]fun η=>glidePhase α t η*f η:=
  MemLp.coeFn_toLp _

theorem glidePhaseMul_norm (α t:ℝ)(f:GlideL2):‖glidePhaseMul α t f‖=‖f‖:=by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [glidePhaseMul_ae α t f] with η hη
  rw [hη,norm_mul,glidePhase_norm,one_mul]

def glidePhaseLinear (α t:ℝ):GlideL2 →ₗ[ℂ]GlideL2 where
  toFun:=glidePhaseMul α t
  map_add' f g:=by
    apply Lp.ext
    filter_upwards [glidePhaseMul_ae α t (f+g),glidePhaseMul_ae α t f,glidePhaseMul_ae α t g,
      Lp.coeFn_add f g,Lp.coeFn_add (glidePhaseMul α t f) (glidePhaseMul α t g)] with x h1 h2 h3 h4 h5
    rw [h1,h5,h4]
    simp [Pi.add_apply,h2,h3,mul_add]
  map_smul' c f:=by
    apply Lp.ext
    filter_upwards [glidePhaseMul_ae α t (c•f),glidePhaseMul_ae α t f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (glidePhaseMul α t f)] with x h1 h2 h3 h4
    change glidePhaseMul α t (c•f) x=(c•glidePhaseMul α t f) x
    rw [h1,h4,h3]
    simp only [Pi.smul_apply,smul_eq_mul,h2]
    ring

def glidePhaseCLM (α t:ℝ):GlideL2 →L[ℂ]GlideL2:=
  (glidePhaseLinear α t).mkContinuous 1 (fun f=>by change ‖glidePhaseMul α t f‖ ≤ 1*‖f‖;rw [glidePhaseMul_norm,one_mul])

def glideEvolution (α t:ℝ):GlideL2 →L[ℂ]GlideL2:=
  fourierInvCLM ℂ GlideL2 ∘L glidePhaseCLM α t ∘L fourierCLM ℂ GlideL2

def glideWaveFourier (α t:ℝ)(f:GlideSchwartz)(η:ℝ):ℂ:=
  glidePhase α t η*(𝓕 f) η

def glideObserve (α t:ℝ)(f:GlideSchwartz)(x:ℝ):ℂ:=
  (𝓕⁻ (glideWaveFourier α t f)) x

def GlideDiverges (α:ℝ)(f:GlideL2)(x:ℝ):Prop:=
  ∀R eps:ℝ,0<eps→∃t:ℚ,0<t ∧ (t:ℝ)<eps ∧ R<‖glideEvolution α (t:ℝ) f x‖

structure GlideInputs where
  p : ℕ → ℝ≥0∞
  p_ge : ∀j,1 ≤ p j
  symbol : ℕ → ℝ → ℂ
  smooth : ∀j,(symbol j).HasTemperateGrowth

instance glide_fact (P:GlideInputs)(j:ℕ):Fact (1 ≤ P.p j):=⟨P.p_ge j⟩

abbrev GlideWeightedSpace (P:GlideInputs)(j:ℕ):=Lp ℂ (P.p j) (volume:Measure ℝ)

def glideWeighted (P:GlideInputs)(j:ℕ):GlideSchwartz →L[ℂ] GlideWeightedSpace P j:=
  SchwartzMap.toLpCLM ℂ ℂ (P.p j) volume ∘L
    SchwartzMap.fourierMultiplierCLM ℂ (P.symbol j)

def glideReal (f:GlideSchwartz):Prop:=∀x,(f x).im=0

structure GlideStage where
  f : GlideSchwartz
  times : Finset ℚ
  E : Set ℝ

def glideInputHypothesis (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞):Prop:=
  ∀(a B η eps:ℝ),0<a → a<1/4 → 1 ≤ B → 0<η → 0<eps → ∀k:ℕ,
    ∃s:GlideStage,glideReal s.f ∧ MeasurableSet s.E ∧ 
      ‖s.f.toLp 2‖ ≤ eps ∧ (∀j ≤ k,‖glideWeighted P j s.f‖ ≤ eps) ∧ 
      (∀t ∈ s.times,a<(t:ℝ) ∧ (t:ℝ)<2*a) ∧ 
      (∀x ∈ s.E,∃t ∈ s.times,1 ≤ ‖glideObserve α (t:ℝ) s.f x‖) ∧ 
      (∀l r:ℝ,-B ≤ l → r ≤ B → c*volume (Icc l r) ≤ volume (s.E∩Icc l r)+ENNReal.ofReal η)

def glidePaperSymbol (s γ κ τ:ℝ)(η:ℝ):ℂ:=
  (actualJapanese (2*Real.pi*η)^s*actualLogWeight γ κ τ (2*Real.pi*η):ℝ)

def shortWeightedInput (s γ:ℝ)(f:GlideSchwartz):GlideSchwartz:=
  SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol s γ 0 0) f

def shortDifferenceObserve (α t:ℝ)(f:GlideSchwartz)(x:ℝ):ℂ:=glideObserve α t f x-f x

def shortDifferenceMaximal (α T:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆t : {t:ℝ // |t|≤T}, ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖

def shortDifferenceInfinityNorm (α T:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  essSup (shortDifferenceMaximal α T f) volume

def shortDifferenceFiniteNorm (α T b:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  (∫⁻ x,shortDifferenceMaximal α T f x^b)^(1/b)

def shortPositiveDifferenceMaximal (α T:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆t : {t:ℝ // 0<t ∧ t≤T}, ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖

def shortPositiveDifferenceInfinityNorm (α T:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  essSup (shortPositiveDifferenceMaximal α T f) volume

def shortPositiveDifferenceFiniteNorm (α T b:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  (∫⁻ x,shortPositiveDifferenceMaximal α T f x^b)^(1/b)

def shortFiniteOutputConstant (α s γ b T:ℝ):ℝ≥0∞:=
  ⨆f:{f:GlideSchwartz // f≠0},shortDifferenceFiniteNorm α T b f.val/eLpNorm (shortWeightedInput s γ f.val) 1 volume

def shortFiniteInputConstant (α s γ T:ℝ)(p:ℝ≥0∞):ℝ≥0∞:=
  ⨆f:{f:GlideSchwartz // f≠0},shortDifferenceInfinityNorm α T f.val/eLpNorm (shortWeightedInput s γ f.val) p volume

def shortPositiveFiniteOutputConstant (α s γ b T:ℝ):ℝ≥0∞:=
  ⨆f:{f:GlideSchwartz // f≠0},shortPositiveDifferenceFiniteNorm α T b f.val/eLpNorm (shortWeightedInput s γ f.val) 1 volume

def shortPositiveFiniteInputConstant (α s γ T:ℝ)(p:ℝ≥0∞):ℝ≥0∞:=
  ⨆f:{f:GlideSchwartz // f≠0},shortPositiveDifferenceInfinityNorm α T f.val/eLpNorm (shortWeightedInput s γ f.val) p volume

def shortRatesEndpointCritical (α b:ℝ):ℝ:=max (1-1/b) ((1-α)*(1-1/b)+α/2)

def paperTruncatedMaximal (α a:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆t:{t:ℝ//t∈Ioo a (2*a)},ENNReal.ofReal ‖glideObserve α t.val f x‖

def paperTruncatedBand (M:ℝ)(f:GlideSchwartz):Prop:=
  ∀ξ:ℝ,M≤|2*Real.pi*ξ|→(𝓕 f) ξ=0

def paperTruncatedWeakConstant (α s a M:ℝ)(p:ℝ≥0∞)(U:Set ℝ):ℝ≥0∞:=
  sSup {r|∃f:GlideSchwartz,f≠0∧paperTruncatedBand M f∧
    ∃E:Set ℝ,MeasurableSet E∧E⊆U∧0<volume E∧volume E<⊤∧
    ∃ell:ℝ,0<ell∧
      (∀ᵐx∂volume.restrict E,ENNReal.ofReal ell≤paperTruncatedMaximal α a f x)∧
      r=ENNReal.ofReal ell*(volume E)^((1/p).toReal)/eLpNorm (shortWeightedInput s 0 f) p volume}

def paperTruncatedDistributionConstant (α s a M:ℝ)(p:ℝ≥0∞)(U:Set ℝ):ℝ≥0∞:=
  sSup {r|∃f:GlideSchwartz,f≠0∧paperTruncatedBand M f∧
    ∃ell:ℝ,0<ell∧
      r=ENNReal.ofReal ell*(volume {x|x∈U∧ENNReal.ofReal ell<paperTruncatedMaximal α a f x})^((1/p).toReal)/
        eLpNorm (shortWeightedInput s 0 f) p volume}

def actualMixedDistributionBound (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C∧∀g:GlideSchwartz,∀t>0,
    volume {x∈U | ENNReal.ofReal t<actualEndpointMaximal α s γ κ τ g x}≤
      (ENNReal.ofReal C*eLpNorm g p volume/ENNReal.ofReal t)^q.toReal

def mainPaperWeight (s γ κ τ:ℝ)(f:GlideSchwartz):GlideSchwartz:=
  SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol s γ κ τ) f

def actualPaperMaximal (α:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆t:↥{t:ℝ | |t|≤1},ENNReal.ofReal ‖glideObserve α t.val f x‖

def actualPaperWeightedStrong (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C∧∀f:GlideSchwartz,
    eLpNorm (actualPaperMaximal α f) q (volume.restrict U)≤
      ENNReal.ofReal C*eLpNorm (mainPaperWeight s γ κ τ f) p volume

def actualPaperWeightedDistribution (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C∧∀f:GlideSchwartz,∀a>0,
    volume {x∈U | ENNReal.ofReal a<actualPaperMaximal α f x}≤
      (ENNReal.ofReal C*eLpNorm (mainPaperWeight s γ κ τ f) p volume/ENNReal.ofReal a)^q.toReal

def shortInteriorLpNorm (p:ℝ)(f:ℝ→ℂ):ℝ≥0∞:=
  (∫⁻x,‖f x‖ₑ^p)^(1/p)

def shortInteriorMaxNorm (α T q:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  (∫⁻x, (shortDifferenceMaximal α T f x)^q)^(1/q)

def shortDifferencePositiveMaximal (α T:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆ t:{t:ℝ//0<t ∧ t≤T},ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖

def shortInteriorPositiveMaxNorm (α T q:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  (∫⁻x,(shortDifferencePositiveMaximal α T f x)^q)^(1/q)

def shortInteriorLog (x:ℝ):ℝ:=actualLogLevel 1 x

def shortInteriorExactRate (α p q s γ T:ℝ):ℝ:=
    if s<1/p-1/q+α then (T^(-1/α))^(1/p-1/q-s)*shortInteriorLog (T^(-1/α))^(-γ)
    else if s=1/p-1/q+α then T*max 1 (shortInteriorLog (T^(-1/α))^(-γ)) else T

def shortInteriorOperatorNorm (α s γ p q T:ℝ):ℝ≥0∞:=
  ⨆ f:{f:GlideSchwartz//f≠0},shortInteriorMaxNorm α T q f.val / shortInteriorLpNorm p (shortWeightedInput s γ f.val)

def shortInteriorPositiveOperatorNorm (α s γ p q T:ℝ):ℝ≥0∞:=
  ⨆ f:{f:GlideSchwartz//f≠0},shortInteriorPositiveMaxNorm α T q f.val / shortInteriorLpNorm p (shortWeightedInput s γ f.val)

end R532Statement

namespace R532Statement
open CFJLZSelection

def statement_paper_actualMain_real_time_sup : Prop :=
  ∀ {α:ℝ}(hα:0<α)(s γ κ τ x:ℝ)(f:GlideSchwartz),
  actualEndpointMaximal α s γ κ τ f x=
      ⨆ (t:↥{t:ℝ | |t|≤1}),ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ t.val x f‖

def statement_paper_actualMain_weak_distribution_iff : Prop :=
  ∀ {α s γ κ τ:ℝ}(hα:0<α){p q:ℝ≥0∞}
    (hq:1≤ q)(hqt:q≠⊤){U:Set ℝ}(hU:MeasurableSet U),
  actualMixedWeakBound α s γ κ τ p q U↔actualMixedDistributionBound α s γ κ τ p q U

def statement_paper_actualPaperWeightedStrong_iff : Prop :=
  ∀ {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ),
  actualPaperWeightedStrong α s γ κ τ p q U↔mainPaperStrongBound α s γ κ τ p q U

def statement_paper_actualPaperWeightedDistribution_iff : Prop :=
  ∀ {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ)
    (hq:1≤ q)(hqt:q≠⊤)(hU:MeasurableSet U),
  actualPaperWeightedDistribution α s γ κ τ p q U↔actualMixedWeakBound α s γ κ τ p q U

def statement_paper_actualMain_mixed_below_failure : Prop :=
  ∀ {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤ p)(hs:s<actualMixedCriticalOrder α p q)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  ¬actualMixedWeakBound α s γ κ τ p q U

def statement_paper_actualMain_mixed_one_output_pure : Prop :=
  ∀ {α:ℝ}(hα:0<α)(hα1:α<1)
    {q:ℝ≥0∞}(hq:1<q)(hqt:q≠⊤){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  actualMixedWeakBound α (actualMixedCriticalOrder α 1 q) 0 0 0 1 q univ ∧
      ¬mainPaperStrongBound α (actualMixedCriticalOrder α 1 q) 0 0 0 1 q U

def statement_paper_actualMain_mixed_critical_bad : Prop :=
  ∀ {α:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤ p)(hBad:(p=1∧q=1)∨(p=3∧q=3)∨q=⊤)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  ¬actualMixedWeakBound α (actualMixedCriticalOrder α p q) 0 0 0 p q U

def statement_paper_actualMain_mixed_crossing : Prop :=
  ∀ {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3),
  ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      actualLorentzPower volume (fun x=>((actualEndpointMaximal α
        (actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal (2*p/(p-1)))) 0 0 0 g x).toReal:ℂ)) p
        ≤ K*(∫⁻x,‖g x‖ₑ^p)

def statement_paper_actualMixed_q_lt_p_global_failure : Prop :=
  ∀ {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)
    {p q:ℝ≥0∞}(hq:1≤ q)(hqp:q<p),
  ¬actualMixedWeakBound α s γ κ τ p q univ

def statement_paper_actualMain_singular_output_finite : Prop :=
  ∀ {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {q:ℝ≥0∞}(hq:1<q)(hqt:q≠⊤){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  (mainPaperStrongBound α (actualMixedCriticalOrder α 1 q) γ 0 0 1 q U↔(1/q).toReal<γ)∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α 1 q) γ 0 0 1 q U↔0≤ γ)

def statement_paper_actualMain_singular_input_infty : Prop :=
  ∀ {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {p:ℝ≥0∞}(hp:1<p){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  (mainPaperStrongBound α (actualMixedCriticalOrder α p ⊤) γ 0 0 p ⊤ U↔(1/(ENNReal.conjExponent p)).toReal<γ)∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α p ⊤) γ 0 0 p ⊤ U↔(1/(ENNReal.conjExponent p)).toReal<γ)

def statement_paper_actualMain_singular_both_infty : Prop :=
  ∀ {α γ:ℝ}(hα:0<α)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  (mainPaperStrongBound α (actualMixedCriticalOrder α 1 ⊤) γ 0 0 1 ⊤ U↔1<γ)∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α 1 ⊤) γ 0 0 1 ⊤ U↔1<γ)

def statement_paper_actualMain_singular_both_one : Prop :=
  ∀ {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  (mainPaperStrongBound α (actualMixedCriticalOrder α 1 1) γ 0 0 1 1 U↔1<γ)∧
      (γ≤0→¬actualMixedWeakBound α (actualMixedCriticalOrder α 1 1) γ 0 0 1 1 U)∧
      (1<γ→actualMixedWeakBound α (actualMixedCriticalOrder α 1 1) γ 0 0 1 1 U)

def statement_paper_actualMain_cubic_critical_log_failure : Prop :=
  ∀ {α γ:ℝ}(hα:0<α)(hα1:α<1)(hγ:γ≤0)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  ¬actualMixedWeakBound α (actualMixedCriticalOrder α 3 3) γ 0 0 3 3 U

def statement_paper_actualMixed_q_lt_p_local_log_power_necessary : Prop :=
  ∀ {α s γ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:1≤ q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hWeak:actualMixedWeakBound α s γ 0 0 p q U),
  (3<q→ α*(1/2-(1/q).toReal)≤ s ∧ (s=α*(1/2-(1/q).toReal)→0≤ γ)) ∧
    (q≤3→p<3→ α/2*(1/p).toReal≤ s) ∧
    (q≤3→3≤ p→ α/6≤ s)

def statement_paper_actualMain_local_below_necessity_all_logs : Prop :=
  ∀ {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:1≤ q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)
    (H:actualMixedWeakBound α s γ κ τ p q U),
  (3<q→α*(1/2-(1/q).toReal)≤ s)∧
    (q≤3→p<3→α/2*(1/p).toReal≤ s)∧(q≤3→3≤ p→α/6≤ s)

def statement_paper_actual_first_endpoint_divergence : Prop :=
  ∀ {α γ κ:ℝ}(hα:0<α)(hα₁:α<1)
    (hWeight:∀ᶠ x:ℝ in atTop,1≤ actualLogWeight 0 γ κ x)
    (hSmall:actualLogWeight 0 γ κ =o[atTop] actualLogLevel 2),
  ∃f:GlideL2,(∀ᵐ x∂volume,(f x).im=0) ∧
      (∃g:Lp ℂ 1 (volume:Measure ℝ),
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/2) 0 γ κ)
          (f:TemperedDistribution ℝ ℂ)=(g:TemperedDistribution ℝ ℂ))∧
      ∀ᵐ x∂volume,GlideDiverges α f x

def statement_paper_actual_cubic_endpoint_divergence : Prop :=
  ∀ {α γ κ:ℝ}(hα:0<α)(hα1:α<1)
    (hW:∀ᶠ x:ℝ in atTop,1≤ actualLogWeight 0 γ κ x)
    (hSeries:¬Summable (fun j:ℕ=>((j+2:ℕ):ℝ)^(-2*γ)*(Real.log ((j+2:ℕ):ℝ))^(-2*κ))),
  ∃f:GlideL2,(∀ᵐ x∂volume,(f x).im=0) ∧
      (∃g₂:Lp ℂ 2 (volume:Measure ℝ),∃gInf:Lp ℂ ⊤ (volume:Measure ℝ),
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ)
          (f:TemperedDistribution ℝ ℂ)=(g₂:TemperedDistribution ℝ ℂ) ∧
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ)
          (f:TemperedDistribution ℝ ℂ)=(gInf:TemperedDistribution ℝ ℂ)) ∧
      ∀ᵐ x∂volume,GlideDiverges α f x

def statement_paper_actual_cubic_borderline_divergence : Prop :=
  ∀ {α:ℝ}(hα:0<α)(hα1:α<1),
  ∃f:GlideL2,(∀ᵐ x∂volume,(f x).im=0) ∧
      (∃g₂:Lp ℂ 2 (volume:Measure ℝ),∃gInf:Lp ℂ ⊤ (volume:Measure ℝ),
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 (1/2) (1/2))
          (f:TemperedDistribution ℝ ℂ)=(g₂:TemperedDistribution ℝ ℂ) ∧
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 (1/2) (1/2))
          (f:TemperedDistribution ℝ ℂ)=(gInf:TemperedDistribution ℝ ℂ)) ∧
      ∀ᵐ x∂volume,GlideDiverges α f x

def statement_paper_actual_first_endpoint_truncated_weak_constant : Prop :=
  ∀ {α a:ℝ}(hα:0<α)(hα1:α<1)(ha:0<a)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  ∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*Real.log (Real.log M))≤ paperTruncatedWeakConstant α (α/2) a M 1 U

def statement_paper_actual_cubic_endpoint_truncated_weak_constant : Prop :=
  ∀ {α a:ℝ}(hα:0<α)(hα1:α<1)(ha:0<a)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  ∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*Real.sqrt (Real.log (Real.log M)))≤ paperTruncatedWeakConstant α (α/6) a M 3 U

def statement_paper_actual_first_endpoint_truncated_distribution_constant : Prop :=
  ∀ {α a:ℝ}(hα:0<α)(hα1:α<1)(ha:0<a)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  ∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*Real.log (Real.log M))≤ paperTruncatedDistributionConstant α (α/2) a M 1 U

def statement_paper_actual_cubic_endpoint_truncated_distribution_constant : Prop :=
  ∀ {α a:ℝ}(hα:0<α)(hα1:α<1)(ha:0<a)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  ∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*Real.sqrt (Real.log (Real.log M)))≤ paperTruncatedDistributionConstant α (α/6) a M 3 U

def statement_paper_actual_kernel_near_envelope : Prop :=
  ∀ {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ),
  ∃C:ℝ,0<C∧∀t:ℝ,|t| ≤1→∀x:ℝ,0< |x| →|x| ≤1/2→
      ‖actualFractionalKernel α s γ κ τ t x‖≤ C*|x|^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/ |x|)

def statement_paper_actual_kernel_away_envelope : Prop :=
  ∀ {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ)
    {ε:ℝ}(hε:0<ε),
  ∃H:ℝ→ℝ,Integrable H∧(∃C>0,∀x,0≤ H x∧H x≤ C)∧
      ∀t:ℝ,|t| ≤1→∀x:ℝ,ε≤ |x| →‖actualFractionalKernel α s γ κ τ t x‖≤ H x

def statement_paper_actual_kernel_smooth_near : Prop :=
  ∀ {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ)
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ 1 χ)(hEven:∀x,χ (-x)=χ x){S:ℝ}(hS:0<S),
  ∃C:ℝ,0<C∧∀M>0,∀t:ℝ,|t| ≤1→∀x:ℝ,0< |x| →|x| ≤1→
      ‖actualSmoothTruncatedKernel χ S M α s γ κ τ t x‖≤
        C*|x|^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/ |x|)

def statement_paper_actual_kernel_smooth_away_envelope : Prop :=
  ∀ {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ)
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ)(hEven:∀x,χ (-x)=χ x){S:ℝ}(hS:0<S)(hχS:∀x:ℝ,S < |x| →χ x=0)
    {ε:ℝ}(hε:0<ε),
  ∃H:ℝ→ℝ,Integrable H∧(∃C>0,∀x,0≤ H x∧H x≤ C)∧
      ∀M≥1,∀t:ℝ,|t| ≤1→∀x:ℝ,ε≤ |x| →‖actualSmoothTruncatedKernel χ (S+1) M α s γ κ τ t x‖≤ H x

def statement_paper_actual_kernel_smooth_limit : Prop :=
  ∀ {α s t x:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (ht:|t| ≤1)(hx:x≠0)(γ κ τ:ℝ)(χ:ℝ→ℝ)(hχ:ContDiff ℝ 1 χ)
    (hEven:∀x,χ (-x)=χ x){a S:ℝ}(ha:0<a)(haS:a≤ S)
    (hOne:∀x∈Icc (0:ℝ) a,χ x=1),
  Tendsto (fun M:ℝ=>actualSmoothTruncatedKernel χ S M α s γ κ τ t x) atTop
      (𝓝 (actualFractionalKernel α s γ κ τ t x))

def statement_paper_actual_kernel_zero_literal : Prop :=
  ∀ {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ),
  Tendsto (fun r:ℝ=>((r^(1-s)*actualLogWeight γ κ τ (1/r):ℝ):ℂ)*actualFractionalKernel α s γ κ τ 0 r)
      (𝓝[>] 0) (𝓝 ((Real.Gamma (1-s)*Real.sin (Real.pi*s/2)/Real.pi:ℝ):ℂ))

def statement_paper_actual_fractional_stationary_literal_all_time : Prop :=
  ∀ {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (ht:0<t)(γ κ τ:ℝ),
  Tendsto (fun r:ℝ=>actualFractionalKernel α s γ κ τ t r/
      actualFractionalStationaryMain α s γ κ τ t r) (𝓝[>] 0) (𝓝 1)

def statement_paper_actual_fractional_stationary_uniform_compact : Prop :=
  ∀ {a b slo D t₀:ℝ}
    (ha:0<a)(hab:a≤ b)(hb:b<1)(hslo:0<slo)(hD:0≤ D)(ht₀:0<t₀),
  ∀e>0,∃r₀:ℝ,0<r₀∧∀α∈Icc a b,∀s∈Icc slo (1/2),∀γ∈Icc (-D) D,∀κ∈Icc (-D) D,∀τ∈Icc (-D) D,
      ∀t∈Icc t₀ 1,∀r∈Ioo 0 r₀,
      ‖actualFractionalKernel α s γ κ τ t r/actualFractionalStationaryMain α s γ κ τ t r-1‖<e

def statement_paper_actual_proposition2_2 : Prop :=
  ∀ {α:ℝ}(hα:0<α)(hα1:α<1)(U:Set ℝ)(hU:IsOpen U)(hne:U.Nonempty)(p:Bool),
  Tendsto (fun ε:ℝ=>ε*(actualBlowupNorm α (α/2+ε) 0 U p).toReal)
      (𝓝[>] 0) (𝓝 (Real.sqrt (2*α*(1-α)/Real.pi)))∧
    Tendsto (fun ε:ℝ=>ε*(actualBlowupNorm α (α/2) (1+ε) U p).toReal)
      (𝓝[>] 0) (𝓝 (Real.sqrt (2*α*(1-α)/Real.pi)))

def statement_paper_actual_paper_prop31_mixed_raw : Prop :=
  ∀ (C:ℕ→ℝ)(c Cstar p:ℝ)(hc:0<c)(hp:2≤ p)(hp3:p<3)
    (hC:∀j,0≤ C j),
  ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→
      ∀(X T:ℝ→ℝ),Measurable X→Measurable T→∀a b R:ℝ,|a|≤1→1≤ R→
      (∀w∈E,|T w|≤ R)→(∀w∈E,w=a*X w+b*T w)→
      (∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤ Cstar)→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      Measure.map (fun w=>(X w,T w)) (volume.restrict E) {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*R^(1/2-1/p)*paperAnnularPNorm p g/t)^(2*p/(p-1)))

def statement_paper_actual_paper_prop31_cubic_raw : Prop :=
  ∀ (C:ℕ→ℝ)(c Cstar q:ℝ)(hc:0<c)(hq:3<q)
    (hC:∀j,0≤ C j),
  ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→
      ∀(X T:ℝ→ℝ),Measurable X→Measurable T→∀a b R:ℝ,|a|≤1→1≤ R→
      (∀w∈E,|T w|≤ R)→(∀w∈E,w=a*X w+b*T w)→
      (∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤ Cstar)→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      Measure.map (fun w=>(X w,T w)) (volume.restrict E) {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*R^(1/6:ℝ)*paperAnnularPNorm 3 g/t)^q)

def statement_paper_actual_paper_prop31_mixed_subtype : Prop :=
  ∀ (C:ℕ→ℝ)(c Cstar p:ℝ)(hc:0<c)(hp:2≤ p)(hp3:p<3)
    (hC:∀j,0≤ C j),
  ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→
      ∀(X T:E→ℝ),Measurable X→Measurable T→∀a b R:ℝ,|a|≤1→1≤ R→
      (∀w:E,|T w|≤ R)→(∀w:E,(w:ℝ)=a*X w+b*T w)→
      (∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤ Cstar)→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      Measure.map (fun w:E=>(X w,T w)) (Measure.comap Subtype.val (volume:Measure ℝ))
        {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*R^(1/2-1/p)*paperAnnularPNorm p g/t)^(2*p/(p-1)))

def statement_paper_actual_paper_prop31_cubic_subtype : Prop :=
  ∀ (C:ℕ→ℝ)(c Cstar q:ℝ)(hc:0<c)(hq:3<q)
    (hC:∀j,0≤ C j),
  ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→
      ∀(X T:E→ℝ),Measurable X→Measurable T→∀a b R:ℝ,|a|≤1→1≤ R→
      (∀w:E,|T w|≤ R)→(∀w:E,(w:ℝ)=a*X w+b*T w)→
      (∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤ Cstar)→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      Measure.map (fun w:E=>(X w,T w)) (Measure.comap Subtype.val (volume:Measure ℝ))
        {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*R^(1/6:ℝ)*paperAnnularPNorm 3 g/t)^q)

def statement_paper_actual_physical_annular_mass : Prop :=
  ∀ (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ),
  ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀N≥1,
      (∀x∈E,|T x|≤1)→∀g:LinePacket,
      (∫x in E,‖actualPhysicalAnnularOperator α N T χ g x‖)≤
        J*N^(1/p-1/q)*(N^α)^(1/2-1/p)*(volume.real E)^(1-1/q)*(∫y,‖g y‖^p)^(1/p)

def statement_paper_actual_physical_annular_weak : Prop :=
  ∀ (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ),
  ∃J≥0,∀T:ℝ→ℝ,Measurable T→∀N≥1,(∀x,|T x|≤1)→∀g:LinePacket,∀t>0,
      volume {x|t<‖actualPhysicalAnnularOperator α N T χ g x‖}≤
      ENNReal.ofReal ((J*N^(1/p-1/q)*(N^α)^(1/2-1/p)*(∫y,‖g y‖^p)^(1/p)/t)^q)

def statement_paper_actual_lemma4_1 : Prop :=
  ∀ {c C lam:ℝ}(hc:0<c)(hC:0<C)(hLam:1<lam),
  ∃K:ℝ,0≤ K∧∀(E:Set ℝ),MeasurableSet E→volume E≠0→volume E≠⊤→
    ∀(T:ℝ→ℝ),Measurable T→∀(a:ℕ→ℝ),(∀j,0<a j)→
      (∀j,lam*a j≤ a (j+1))→∀δ:ℝ,0<δ→δ<1/8→
    let L:ℝ:=(volume E).toReal
    ∃S:ℕ→Set ℝ,(∀j,MeasurableSet (S j))∧(∀j,S j⊆E)∧
      (∑'j,volume (S j))≤ ENNReal.ofReal (K*(1+Real.log (1/δ))^2*L)∧
      ∀j x,x∈E\S j→volume {y|y∈E\S j∧c*δ*(L*a j)≤|T y-T x|∧|T y-T x|≤ C*δ⁻¹*(L*a j)}≤ ENNReal.ofReal (δ*L)

def statement_paper_actual_theorem4_2_adjoint_weak : Prop :=
  ∀ (F:ActualTimeFamily){p p₀:ℝ}
    (h:ActualCrossingExponents F p p₀),
  (∀(E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h),
      let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
      (∀j,F.adjointENorm u j≠⊤)∧
      Summable (fun j=>(F.adjointENorm u j).toReal^F.p)∧
      (∑'j,(F.adjointENorm u j).toReal^F.p)≤ F.adjointSumConstant*(volume E).toReal^(F.v*F.p))∧
    (∀(I:Finset ℕ)(g:ℕ→ActualL2),
      (∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal p) volume)→∀t>0,
      t*(volume {x|t≤‖F.finiteOutput I g x‖}).toReal^(actualCrossingOutputInv p)≤
        F.adjointSumConstant^F.p⁻¹*
          (∑j∈I,(eLpNorm' (g j:ℝ→ℂ) p volume).toReal^p)^p⁻¹)

def statement_paper_actual_theorem4_2_lorentz : Prop :=
  ∀ (F F₀ F₁:ActualTimeFamily)
    {a p b p₀ a₀ b₀ c sBase:ℝ}
    (h:ActualCrossingExponents F p p₀)(h₀:ActualCrossingExponents F₀ a a₀)
    (h₁:ActualCrossingExponents F₁ b b₀)(hap:a<p)(hpb:p<b)
    (A:ℕ→ActualL2Operator)(hs:F.s=sBase+c/p)(hs₀:F₀.s=sBase+c/a)(hs₁:F₁.s=sBase+c/b)
    (hA:∀j,F.B j=(2:ℝ)^(-(j:ℝ)*F.s)•A j)
    (hA₀:∀j,F₀.B j=(2:ℝ)^(-(j:ℝ)*F₀.s)•A j)
    (hA₁:∀j,F₁.B j=(2:ℝ)^(-(j:ℝ)*F₁.s)•A j),
  ∃K C:ℝ≥0∞,K≠⊤∧C≠⊤∧∀(I:Finset ℕ)(g:ℕ→ActualL2),
      (∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal p) volume)→
      actualLorentzPower volume (F.finiteOutput I g:ℝ→ℂ) p≤ K*(∑j∈I,(eLpNorm' (g j:ℝ→ℂ) p volume)^p)∧
      (∫⁻x,‖F.finiteOutput I g x‖ₑ^(2*F.p))≤ C*(∑j∈I,(eLpNorm' (g j:ℝ→ℂ) p volume)^p)^(2*F.p/p)

def statement_paper_actual_gliding_lemma51 : Prop :=
  ∀ {P:GlideInputs}{α:ℝ}{c:ℝ≥0∞} (h:glideInputHypothesis P α c) (hc:0<c)(hc₁:c ≤ 1),
  ∃f:GlideL2,(∀ᵐ x∂volume,(f x).im=0) ∧ 
      (∀j:ℕ,∃g:GlideWeightedSpace P j,
        TemperedDistribution.fourierMultiplierCLM ℂ (P.symbol j) (f:TemperedDistribution ℝ ℂ)=
          (g:TemperedDistribution ℝ ℂ)) ∧ 
      ∀ᵐ x∂volume,GlideDiverges α f x

def statement_paper_actual_shortTime_literal_finite : Prop :=
  ∀ {α b γ:ℝ}(hα:0<α)(hα1:α<1)
    (hb:1≤ b)(hγ:1<b*γ){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p],
  let s:=shortRatesEndpointCritical α b
    let R:=fun T:ℝ=>T^((s-(1-1/b))/α)*(actualLogLevel 1 (T^(-1/α)))^(1/b-γ)
    ∃c>0,∃C>0,∀T:ℝ,0<T→T≤1/2→
      ENNReal.ofReal (c*R T)≤ shortPositiveFiniteOutputConstant α s γ b T ∧
      shortPositiveFiniteOutputConstant α s γ b T≤ shortFiniteOutputConstant α s γ b T ∧
      shortFiniteOutputConstant α s γ b T≤ ENNReal.ofReal (C*R T) ∧
      ENNReal.ofReal (c*R T)≤ shortPositiveFiniteInputConstant α s γ T p ∧
      shortPositiveFiniteInputConstant α s γ T p≤ shortFiniteInputConstant α s γ T p ∧
      shortFiniteInputConstant α s γ T p≤ ENNReal.ofReal (C*R T)

def statement_paper_actual_shortTime_literal_infinity : Prop :=
  ∀ {α γ:ℝ}(hα:0<α)(hα1:α<1)(hγ:1<γ),
  ∃c>0,∃C>0,∀T:ℝ,0<T→T≤1/2→
      ENNReal.ofReal (c*(actualLogLevel 1 (T^(-1/α)))^(1-γ))≤ shortPositiveFiniteInputConstant α 1 γ T 1 ∧
      shortPositiveFiniteInputConstant α 1 γ T 1≤ shortFiniteInputConstant α 1 γ T 1 ∧
      shortFiniteInputConstant α 1 γ T 1≤ ENNReal.ofReal (C*(actualLogLevel 1 (T^(-1/α)))^(1-γ))

def statement_paper_actualMain_all_strict_actual : Prop :=
  ∀ {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤ p)(hpq:p≤ q)(hs:actualMixedCriticalOrder α p q<s),
  mainPaperStrongBound α s γ κ τ p q univ

def statement_paper_actualMain_nonsingular_critical_strong_actual : Prop :=
  ∀ {α:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1<p)(hpq:p≤ q)(hq:q≠⊤)(hNon:¬(p=3∧q=3)),
  mainPaperStrongBound α (actualMixedCriticalOrder α p q) 0 0 0 p q univ

def statement_paper_actualMain_local_q_lt_p_actual : Prop :=
  ∀ {α s:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:1≤ q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)(hUb:Bornology.IsBounded U),
  (mainPaperStrongBound α s 0 0 0 p q U↔LocalMixedPureRange α s p q)∧
      (actualMixedWeakBound α s 0 0 0 p q U↔LocalMixedPureRange α s p q)

def statement_paper_actualMain_nonsingular_critical_log_actual : Prop :=
  ∀ {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1<p)(hpq:p≤ q)(hq:q≠⊤)(hNon:¬(p=3∧q=3))
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty),
  (mainPaperStrongBound α (actualMixedCriticalOrder α p q) γ 0 0 p q U↔0≤ γ)∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α p q) γ 0 0 p q U↔0≤ γ)

def statement_paper_actualMain_local_q_lt_p_log_actual : Prop :=
  ∀ {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:3<q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)(hUb:Bornology.IsBounded U),
  (mainPaperStrongBound α (α*(1/2-(1/q).toReal)) γ 0 0 p q U↔0≤ γ)∧
      (actualMixedWeakBound α (α*(1/2-(1/q).toReal)) γ 0 0 p q U↔0≤ γ)

def statement_paper_actualMain_local_strictLog_actual : Prop :=
  ∀ {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:1≤ q)(hqp:q<p){U:Set ℝ}(hU:MeasurableSet U)(hUb:Bornology.IsBounded U)
    (hRange:(3<q→α*(1/2-(1/q).toReal)<s)∧
      (q≤3→p<3→α/2*(1/p).toReal<s)∧(q≤3→3≤ p→α/6<s)),
  mainPaperStrongBound α s γ κ τ p q U ∧ actualMixedWeakBound α s γ κ τ p q U

def statement_paper_actualMain_rates_interior_actual : Prop :=
  ∀ {α p q s γ:ℝ}
    (hα:0<α)(hα1:α<1)(hp:1<p)(hpq:p≤ q)
    (hRange:actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)<s ∨
      s=actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)∧(p,q)≠(3,3)∧0≤ γ),
  ∃c C:ℝ,0<c ∧ 0<C ∧ ∀T∈Ioc (0:ℝ) (1/2),
      ENNReal.ofReal (c*shortInteriorExactRate α p q s γ T)≤ shortInteriorPositiveOperatorNorm α s γ p q T ∧
      shortInteriorPositiveOperatorNorm α s γ p q T≤ shortInteriorOperatorNorm α s γ p q T ∧
      shortInteriorOperatorNorm α s γ p q T≤ ENNReal.ofReal (C*shortInteriorExactRate α p q s γ T)

end R532Statement

namespace R532Statement.CFJLZSelection

def phaseToOriginal {C:ℕ→ℝ}{c:ℝ}{φ:ℝ→ℝ}(h:ActualCFJLZPhaseClass C c φ):R532.CFJLZSelection.ActualCFJLZPhaseClass C c φ:=
  ⟨h.smooth,h.bounds,h.nondegenerate⟩
def phaseFromOriginal {C:ℕ→ℝ}{c:ℝ}{φ:ℝ→ℝ}(h:R532.CFJLZSelection.ActualCFJLZPhaseClass C c φ):ActualCFJLZPhaseClass C c φ:=
  ⟨h.smooth,h.bounds,h.nondegenerate⟩
theorem phaseExactIff (C:ℕ→ℝ)(c:ℝ)(φ:ℝ→ℝ):ActualCFJLZPhaseClass C c φ↔R532.CFJLZSelection.ActualCFJLZPhaseClass C c φ:=
  ⟨phaseToOriginal,phaseFromOriginal⟩
end R532Statement.CFJLZSelection
namespace R532Statement
open CFJLZSelection

def timeFamilyToOriginal (F:ActualTimeFamily):R532.ActualTimeFamily where
  B := F.B
  K := F.K
  T := F.T
  a := F.a
  c := F.c
  C := F.C
  rho := F.rho
  lam := F.lam
  M := F.M
  C₁ := F.C₁
  p := F.p
  p₁ := F.p₁
  θ := F.θ
  s := F.s
  s₀ := F.s₀
  s₁ := F.s₁
  v₁ := F.v₁
  hT := F.hT
  ha := F.ha
  hc := F.hc
  hC := F.hC
  hρ := F.hρ
  hLam := F.hLam
  hStep := F.hStep
  hM := F.hM
  hC₁ := F.hC₁
  hp := F.hp
  hp₁ := F.hp₁
  hθ := F.hθ
  hθ1 := F.hθ1
  hpRel := F.hpRel
  hs := F.hs
  hv₁ := F.hv₁
  kernel := F.kernel
  repr := F.repr
  endpoint := F.endpoint

def timeFamilyFromOriginal (F:R532.ActualTimeFamily):ActualTimeFamily where
  B := F.B
  K := F.K
  T := F.T
  a := F.a
  c := F.c
  C := F.C
  rho := F.rho
  lam := F.lam
  M := F.M
  C₁ := F.C₁
  p := F.p
  p₁ := F.p₁
  θ := F.θ
  s := F.s
  s₀ := F.s₀
  s₁ := F.s₁
  v₁ := F.v₁
  hT := F.hT
  ha := F.ha
  hc := F.hc
  hC := F.hC
  hρ := F.hρ
  hLam := F.hLam
  hStep := F.hStep
  hM := F.hM
  hC₁ := F.hC₁
  hp := F.hp
  hp₁ := F.hp₁
  hθ := F.hθ
  hθ1 := F.hθ1
  hpRel := F.hpRel
  hs := F.hs
  hv₁ := F.hv₁
  kernel := F.kernel
  repr := F.repr
  endpoint := F.endpoint

theorem timeFamilyToFrom (F:R532.ActualTimeFamily):timeFamilyToOriginal (timeFamilyFromOriginal F)=F:=by cases F;rfl
theorem timeFamilyFromTo (F:ActualTimeFamily):timeFamilyFromOriginal (timeFamilyToOriginal F)=F:=by cases F;rfl

def glideInputsToOriginal (P:GlideInputs):R532.GlideInputs:=⟨P.p,P.p_ge,P.symbol,P.smooth⟩
def glideInputsFromOriginal (P:R532.GlideInputs):GlideInputs:=⟨P.p,P.p_ge,P.symbol,P.smooth⟩
theorem glideInputsToFrom (P:R532.GlideInputs):glideInputsToOriginal (glideInputsFromOriginal P)=P:=by cases P;rfl
theorem glideInputsFromTo (P:GlideInputs):glideInputsFromOriginal (glideInputsToOriginal P)=P:=by cases P;rfl

def glideStageToOriginal (s:GlideStage):R532.GlideStage:=⟨s.f,s.times,s.E⟩
def glideStageFromOriginal (s:R532.GlideStage):GlideStage:=⟨s.f,s.times,s.E⟩
theorem glideStageToFrom (s:R532.GlideStage):glideStageToOriginal (glideStageFromOriginal s)=s:=by cases s;rfl
theorem glideStageFromTo (s:GlideStage):glideStageFromOriginal (glideStageToOriginal s)=s:=by cases s;rfl

theorem glideInputExactIff (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞):glideInputHypothesis P α c↔R532.glideInputHypothesis (glideInputsToOriginal P) α c:=by
  constructor
  · intro h a B η eps ha ha1 hB hη hε k
    obtain ⟨s,hs⟩:=h a B η eps ha ha1 hB hη hε k
    exact ⟨glideStageToOriginal s,hs⟩
  · intro h a B η eps ha ha1 hB hη hε k
    obtain ⟨s,hs⟩:=h a B η eps ha ha1 hB hη hε k
    exact ⟨glideStageFromOriginal s,hs⟩
end R532Statement

namespace R532Statement
open CFJLZSelection
theorem _root_.R532.paper_actualMain_real_time_sup : statement_paper_actualMain_real_time_sup := @R532.actualMain_real_time_sup
theorem _root_.R532.paper_actualMain_weak_distribution_iff : statement_paper_actualMain_weak_distribution_iff := @R532.actualMain_weak_distribution_iff
theorem _root_.R532.paper_actualPaperWeightedStrong_iff : statement_paper_actualPaperWeightedStrong_iff := @R532.actualPaperWeightedStrong_iff
theorem _root_.R532.paper_actualPaperWeightedDistribution_iff : statement_paper_actualPaperWeightedDistribution_iff := @R532.actualPaperWeightedDistribution_iff
theorem _root_.R532.paper_actualMain_mixed_below_failure : statement_paper_actualMain_mixed_below_failure := @R532.actualMain_mixed_below_failure
theorem _root_.R532.paper_actualMain_mixed_one_output_pure : statement_paper_actualMain_mixed_one_output_pure := @R532.actualMain_mixed_one_output_pure
theorem _root_.R532.paper_actualMain_mixed_critical_bad : statement_paper_actualMain_mixed_critical_bad := @R532.actualMain_mixed_critical_bad
theorem _root_.R532.paper_actualMain_mixed_crossing : statement_paper_actualMain_mixed_crossing := @R532.actualMain_mixed_crossing
theorem _root_.R532.paper_actualMixed_q_lt_p_global_failure : statement_paper_actualMixed_q_lt_p_global_failure := @R532.actualMixed_q_lt_p_global_failure
theorem _root_.R532.paper_actualMain_singular_output_finite : statement_paper_actualMain_singular_output_finite := @R532.actualMain_singular_output_finite
theorem _root_.R532.paper_actualMain_singular_input_infty : statement_paper_actualMain_singular_input_infty := @R532.actualMain_singular_input_infty
theorem _root_.R532.paper_actualMain_singular_both_infty : statement_paper_actualMain_singular_both_infty := @R532.actualMain_singular_both_infty
theorem _root_.R532.paper_actualMain_singular_both_one : statement_paper_actualMain_singular_both_one := @R532.actualMain_singular_both_one
theorem _root_.R532.paper_actualMain_cubic_critical_log_failure : statement_paper_actualMain_cubic_critical_log_failure := @R532.actualMain_cubic_critical_log_failure
theorem _root_.R532.paper_actualMixed_q_lt_p_local_log_power_necessary : statement_paper_actualMixed_q_lt_p_local_log_power_necessary := @R532.actualMixed_q_lt_p_local_log_power_necessary
theorem _root_.R532.paper_actualMain_local_below_necessity_all_logs : statement_paper_actualMain_local_below_necessity_all_logs := @R532.actualMain_local_below_necessity_all_logs
theorem _root_.R532.paper_actual_first_endpoint_divergence : statement_paper_actual_first_endpoint_divergence := @R532.actual_first_endpoint_divergence
theorem _root_.R532.paper_actual_cubic_endpoint_divergence : statement_paper_actual_cubic_endpoint_divergence := @R532.actual_cubic_endpoint_divergence
theorem _root_.R532.paper_actual_cubic_borderline_divergence : statement_paper_actual_cubic_borderline_divergence := @R532.actual_cubic_borderline_divergence
theorem _root_.R532.paper_actual_first_endpoint_truncated_weak_constant : statement_paper_actual_first_endpoint_truncated_weak_constant := @R532.actual_first_endpoint_truncated_weak_constant
theorem _root_.R532.paper_actual_cubic_endpoint_truncated_weak_constant : statement_paper_actual_cubic_endpoint_truncated_weak_constant := @R532.actual_cubic_endpoint_truncated_weak_constant
theorem _root_.R532.paper_actual_first_endpoint_truncated_distribution_constant : statement_paper_actual_first_endpoint_truncated_distribution_constant := @R532.actual_first_endpoint_truncated_distribution_constant
theorem _root_.R532.paper_actual_cubic_endpoint_truncated_distribution_constant : statement_paper_actual_cubic_endpoint_truncated_distribution_constant := @R532.actual_cubic_endpoint_truncated_distribution_constant
theorem _root_.R532.paper_actual_kernel_near_envelope : statement_paper_actual_kernel_near_envelope := @R532.actual_kernel_near_envelope
theorem _root_.R532.paper_actual_kernel_away_envelope : statement_paper_actual_kernel_away_envelope := @R532.actual_kernel_away_envelope
theorem _root_.R532.paper_actual_kernel_smooth_near : statement_paper_actual_kernel_smooth_near := @R532.actual_kernel_smooth_near
theorem _root_.R532.paper_actual_kernel_smooth_away_envelope : statement_paper_actual_kernel_smooth_away_envelope := @R532.actual_kernel_smooth_away_envelope
theorem _root_.R532.paper_actual_kernel_smooth_limit : statement_paper_actual_kernel_smooth_limit := @R532.actual_kernel_smooth_limit
theorem _root_.R532.paper_actual_kernel_zero_literal : statement_paper_actual_kernel_zero_literal := @R532.actual_kernel_zero_literal
theorem _root_.R532.paper_actual_fractional_stationary_literal_all_time : statement_paper_actual_fractional_stationary_literal_all_time := @R532.actual_fractional_stationary_literal_all_time
theorem _root_.R532.paper_actual_fractional_stationary_uniform_compact : statement_paper_actual_fractional_stationary_uniform_compact := @R532.actual_fractional_stationary_uniform_compact
theorem _root_.R532.paper_actual_proposition2_2 : statement_paper_actual_proposition2_2 := @R532.actual_proposition2_2
theorem _root_.R532.paper_actual_paper_prop31_mixed_raw : statement_paper_actual_paper_prop31_mixed_raw := by
  intro C c Cstar p hc hp hp3 hC
  obtain ⟨A,hA,H⟩:=R532.actual_paper_prop31_mixed_raw C c Cstar p hc hp hp3 hC
  refine ⟨A,hA,?_⟩
  intro E hE φ hφ
  exact H hE (phaseToOriginal hφ)
theorem _root_.R532.paper_actual_paper_prop31_cubic_raw : statement_paper_actual_paper_prop31_cubic_raw := by
  intro C c Cstar q hc hq hC
  obtain ⟨A,hA,H⟩:=R532.actual_paper_prop31_cubic_raw C c Cstar q hc hq hC
  refine ⟨A,hA,?_⟩
  intro E hE φ hφ
  exact H hE (phaseToOriginal hφ)
theorem _root_.R532.paper_actual_paper_prop31_mixed_subtype : statement_paper_actual_paper_prop31_mixed_subtype := by
  intro C c Cstar p hc hp hp3 hC
  obtain ⟨A,hA,H⟩:=R532.actual_paper_prop31_mixed_subtype C c Cstar p hc hp hp3 hC
  refine ⟨A,hA,?_⟩
  intro E hE φ hφ
  exact H hE (phaseToOriginal hφ)
theorem _root_.R532.paper_actual_paper_prop31_cubic_subtype : statement_paper_actual_paper_prop31_cubic_subtype := by
  intro C c Cstar q hc hq hC
  obtain ⟨A,hA,H⟩:=R532.actual_paper_prop31_cubic_subtype C c Cstar q hc hq hC
  refine ⟨A,hA,?_⟩
  intro E hE φ hφ
  exact H hE (phaseToOriginal hφ)
theorem _root_.R532.paper_actual_physical_annular_mass : statement_paper_actual_physical_annular_mass := @R532.actual_physical_annular_mass
theorem _root_.R532.paper_actual_physical_annular_weak : statement_paper_actual_physical_annular_weak := @R532.actual_physical_annular_weak
theorem _root_.R532.paper_actual_lemma4_1 : statement_paper_actual_lemma4_1 := @R532.actual_lemma4_1
theorem _root_.R532.paper_actual_theorem4_2_adjoint_weak : statement_paper_actual_theorem4_2_adjoint_weak := by
  intro F p p₀ h
  exact R532.actual_theorem4_2_adjoint_weak (timeFamilyToOriginal F) h
theorem _root_.R532.paper_actual_theorem4_2_lorentz : statement_paper_actual_theorem4_2_lorentz := by
  intro F F₀ F₁ a p b p₀ a₀ b₀ c sBase h h₀ h₁ hap hpb A hs hs₀ hs₁ hA hA₀ hA₁
  exact R532.actual_theorem4_2_lorentz (timeFamilyToOriginal F) (timeFamilyToOriginal F₀) (timeFamilyToOriginal F₁) h h₀ h₁ hap hpb A hs hs₀ hs₁ hA hA₀ hA₁
theorem _root_.R532.paper_actual_gliding_lemma51 : statement_paper_actual_gliding_lemma51 := by
  intro P α c h hc hc₁
  exact @R532.actual_gliding_lemma51 (glideInputsToOriginal P) α c ((glideInputExactIff P α c).1 h) hc hc₁
theorem _root_.R532.paper_actual_shortTime_literal_finite : statement_paper_actual_shortTime_literal_finite := @R532.actual_shortTime_literal_finite
theorem _root_.R532.paper_actual_shortTime_literal_infinity : statement_paper_actual_shortTime_literal_infinity := @R532.actual_shortTime_literal_infinity
theorem _root_.R532.paper_actualMain_all_strict_actual : statement_paper_actualMain_all_strict_actual := @R532.actualMain_all_strict_actual
theorem _root_.R532.paper_actualMain_nonsingular_critical_strong_actual : statement_paper_actualMain_nonsingular_critical_strong_actual := @R532.actualMain_nonsingular_critical_strong_actual
theorem _root_.R532.paper_actualMain_local_q_lt_p_actual : statement_paper_actualMain_local_q_lt_p_actual := @R532.actualMain_local_q_lt_p_actual
theorem _root_.R532.paper_actualMain_nonsingular_critical_log_actual : statement_paper_actualMain_nonsingular_critical_log_actual := @R532.actualMain_nonsingular_critical_log_actual
theorem _root_.R532.paper_actualMain_local_q_lt_p_log_actual : statement_paper_actualMain_local_q_lt_p_log_actual := @R532.actualMain_local_q_lt_p_log_actual
theorem _root_.R532.paper_actualMain_local_strictLog_actual : statement_paper_actualMain_local_strictLog_actual := @R532.actualMain_local_strictLog_actual
theorem _root_.R532.paper_actualMain_rates_interior_actual : statement_paper_actualMain_rates_interior_actual := @R532.actualMain_rates_interior_actual
end R532Statement
end
