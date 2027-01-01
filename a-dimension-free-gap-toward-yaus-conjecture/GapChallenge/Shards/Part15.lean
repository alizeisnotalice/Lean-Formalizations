module
public import GapChallenge.Shards.Part14
public import Gap.Geometry.HeatDensityComparison
public import Gap.Geometry.TensorHeatStationarity
public import Gap.Recovery.DetectedMass
public import Gap.Recovery.RecoveryDetectorIntegral
public import Gap.Recovery.RoundPerturbationGraph
public import Gap.Recovery.AnnulusMovementRow
public import Gap.Angular.ChargeTensorAdjoint
public import Gap.Angular.PointwiseProjectedScore
public import Mathlib.Analysis.Normed.Operator.Banach
public import Gap.Recovery.RoundActualHeat
public import Gap.Recovery.DisplacementEuclidean
public import Gap.Recovery.RadialDetector
public import Gap.Recovery.WeakSourceHeat
public import Gap.Endpoint.MarkerRepresentative
public import Gap.Recovery.RecoveryMassByDetection
public import Gap.Recovery.AnnulusScoreTime
public import Gap.Recovery.AnnulusSmallParameter


/- Original independently audited shadow block: GapChallenge.Recovery.ActualRecoveryDetectorBracket -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

abbrev DetectorSample (ι : Type*) := ι × (ℝ × (ℝ × Unit))

def detectorArea (β : ι → ℝ → Amb n → ℝ) (p : DetectorSample ι) : ℝ :=
  max 0 (L.s/p.2.1)* (round n).real {x | 0 < β p.1 p.2.1 x}

def detectorOriginal (A : Amb n → End n) (β : ι → ℝ → Amb n → ℝ) (p : DetectorSample ι) : ℝ :=
  L.s⁻¹*(∫ x in {x | 0 < β p.1 p.2.1 x},
    hsSq (correctedTensor L.ρ A L.s (L.f p.1) (L.b p.1) x) ∂round n)

end RecoveryGradientList


end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.RecoveryClippedVolumeBracket -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]


namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

def localizedGradientCost (β : ι → ℝ → Amb n → ℝ) (i : ι) (t : ℝ) : ℝ :=
  L.s*(∫ x in {x | 0 < β i t x},‖gradS (L.f i) x‖^2 ∂round n)

end RecoveryGradientList

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.RoundPrimitiveGraphMap -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

def roundPrimitiveGraphMap (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l) :
    RoundL2 n →L[ℝ] RoundDomain n :=
  let T := shiftedRoundLoad (n := n) 1 1
  let hT := bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one
  let J := roundHeatL2Primitive hn hl
  let P := roundHeatL2At hn l
  let S := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
    (LinearMap.range_eq_top.mpr hT.2)
  S.symm.toContinuousLinearMap.comp (J + (ContinuousLinearMap.id ℝ (RoundL2 n)-P))

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.ClosedRecoveryCharge -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The input to the closed detector is the exact scalar potential of
the local charge, at the requested physical time. -/
def closedRecoveryPrimitive (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l)
    {f : Amb n → ℝ} (hf : MemLp f 2 (round n)) : RoundDomain n :=
  roundPrimitiveGraphMap hn hl (hf.toLp f)

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.WeakRecoveryDetectorBracket -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving RecoveryGradientList
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

def weakDetectorGradient (dψ : ι → ℝ → Amb n → Amb n) (p : DetectorSample ι) : ℝ :=
  L.s*(∫ x,‖dψ p.1 p.2.1 x‖^2 ∂round n)

end RecoveryGradientList


end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.RecoveryRowChargeData -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection
open scoped ENNReal ContDiff Topology

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

/-- The actual amplitude and dyadic band data of (M:24) and (M:6)
at one input. The center is the physical source scale of each row. -/
structure RowDisplacementBandData (L : RecoveryGradientList n ι) (c C a D B : ℝ) where
  center : ι → ℝ × Amb n → ℝ
  center_measurable : ∀ i, Measurable (center i)
  amplitude : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
    ∀ᵐ y ∂L.patch i t, L.f i y ∈ Icc c C
  bands : ∀ j, recoveryBracket L.indices L.weight L.T (fun i t =>
    let U := {x | L.f i x ∈ Icc (c/2) (2*C)} ∩ logarithmicDyadicBands (fun x => center i (t,x)) j
    (∫⁻ x in U,ENNReal.ofReal (L.s*‖gradS (L.f i) x‖^2) ∂round n)+
      ∫⁻ x in U,ENNReal.ofReal |L.b i x| ∂weighted L.ρ) ≤ ENNReal.ofReal B
  heat_bands : ∀ j i, i ∈ L.indices → ∀ᵐ t ∂logTime L.T,
    ∀ r ∈ Ioc 0 (1/2 : ℝ), ∀ᵐ x ∂round n,
      x ∈ logarithmicDyadicBands (fun x => center i (t,x)) j →
      (∫ y,kernel n (r*t) y x ∂L.patch i t) ≤
        D*(L.s/t)*(t/(r*t))^(51/100 : ℝ)*Real.exp (-a*(j:ℝ)^2)

end RecoveryGradientList

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Paper.RecoveryTimeMaskData -/
section
@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Selection Endpoint Moving Heat
open scoped ENNReal ContDiff Topology Classical

namespace RecoveryGradientList
variable {n:ℕ}{ι:Type*}[MeasurableSpace ι][Countable ι][MeasurableSingletonClass ι]
  (L:RecoveryGradientList n ι)

/-- The cutoff conditions are physical only at almost every retained time;
all four nonnegative costs are the original integrated ones. -/
structure AEWeakRecoveryCutoffData (g ψ β : ι → ℝ → Amb n → ℝ)
    (dψ dβ : ι → ℝ → Amb n → Amb n) (B : ℝ) : Prop where
  cutoff : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,∀x,‖x‖=Real.sqrt n →
    0 ≤ ψ i t x ∧ ψ i t x ≤ β i t x ∧ β i t x ≤ 1
  buffer : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,∀x,‖x‖=Real.sqrt n →
    β i t x ≠ 1 → ψ i t x = 0
  patch_one : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ᵐ y ∂L.patch i t, ψ i t y = 1
  local_charge : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,∀x,‖x‖=Real.sqrt n →
    0<β i t x→L.b i x=g i t x
  area : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorArea β (i,t,0,()))) ≤ ENNReal.ofReal B
  inner : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.weakDetectorGradient dψ (i,t,0,()))) ≤ ENNReal.ofReal B
  outer : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.weakDetectorGradient dβ (i,t,1,()))) ≤ ENNReal.ofReal B
  gradient : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.localizedGradientCost β i t)) ≤ ENNReal.ofReal B

end RecoveryGradientList
end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Paper.RecoveryCanonicalLocalData -/
section
@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Selection Endpoint Moving Heat
open scoped ENNReal ContDiff Topology Classical

namespace RecoveryGradientList
variable {n:ℕ}{ι:Type*}[MeasurableSpace ι][Countable ι][MeasurableSingletonClass ι]
  (L:RecoveryGradientList n ι)

/-- Physical closed-Hessian remainder on each square-integrable row.
The arbitrary extension at null bad times has no effect on the original
time bracket; no regularity is inserted at these times. -/
def physicalRemainderAt (hn:0<n)(A:Amb n→End n)(g:Amb n→ℝ)(q:ℝ):ℝ:=
  if hg:MemLp (fun x=>L.ρ x*g x) 2 (round n) then
    L.s⁻¹*(∫x,hsSq (roundH2Hess (closedRecoveryPrimitive hn (le_max_left 0 q) hg) x+
      normalChargeTensor L.ρ A g x-tensorRotationHeat hn q.toNNReal (normalChargeTensor L.ρ A g) x) ∂round n)
  else 0

structure AEWeakLocalChargeData (hn:0<n)(g:ι→ℝ→Amb n→ℝ)
    (A:Amb n→End n)(β:ι→ℝ→Amb n→ℝ)(ε:ι→ℝ→Measure (Amb n))
    (c C J N:ℝ)(R:ℝ→ℝ):Prop where
  positive : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ENNReal.ofReal c • L.patch i t ≤
    (weighted L.ρ).withDensity (fun x => ENNReal.ofReal (max (g i t x) 0))+ε i t
  error : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal ((ε i t).real univ+∫ y,max (-g i t y) 0 ∂weighted L.ρ)) ≤ ENNReal.ofReal N
  original : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorOriginal A β (i,t,0,()))) ≤ ENNReal.ofReal J
  corrected : ∀ h ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc h (min (2*h) 1),
    recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (L.physicalRemainderAt hn A (g i t) (r*t))) ≤ ENNReal.ofReal (C*r^(49/100 : ℝ)+R h)

end RecoveryGradientList
end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Paper.ScalarDistributionM15Lift -/
section
@[expose] public noncomputable section
namespace YauGap.Components
open MeasureTheory Filter Set InnerProductSpace Geometry Selection Moving
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n:ℕ}
abbrev SmoothScalarFields (n:ℕ):Submodule ℝ (Amb n→ℝ) where
  carrier:={f|ContDiff ℝ ∞ f}
  add_mem' := by
    intro V W hV hW
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ W at hW
    exact hV.add hW
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Amb n => (0:ℝ))
    exact contDiff_const
  smul_mem' := by
    intro a V hV
    change ContDiff ℝ ∞ V at hV
    exact hV.const_smul a

theorem smoothScalar (F:SmoothScalarFields n):ContDiff ℝ ∞ F.val:=by exact F.property

def tensorScalarExtract (n:ℕ):SmoothTensorFields n→ₗ[ℝ] SmoothScalarFields n where
  toFun V:=⟨scalarPart n ∘ V.val,by change ContDiff ℝ ∞ _;exact (scalarPart n).contDiff.comp (smoothTensor V)⟩
  map_add' U V:=by
    apply Subtype.ext
    funext x
    exact map_add (scalarPart n) (U.val x) (V.val x)
  map_smul' a V:=by
    apply Subtype.ext
    funext x
    exact map_smul (scalarPart n) a (V.val x)

end YauGap.Components

end
end

/- Original independently audited shadow block: GapChallenge.Paper.ScalarDistributionNativeJet -/
section
@[expose] public noncomputable section
namespace YauGap.Components
open MeasureTheory Filter Set InnerProductSpace Geometry Selection Moving
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n:ℕ}
def scalarNativeJet (t:ℝ)(F:Amb n→ℝ)(x:Amb n):ValueJet n:=
  WithLp.toLp 2 (Real.sqrt t⁻¹*F x,gradS F x)

theorem scalarNativeJet_continuous (t:ℝ){F:Amb n→ℝ}(hF:ContDiff ℝ ∞ F):
    Continuous (scalarNativeJet t F):=
  (WithLp.prod_continuous_toLp 2 ℝ (Amb n)).comp
    ((hF.continuous.const_mul _).prodMk ((contDiff_gradS hF).continuous))

def scalarNativeJetLp (t:ℝ)(F:SmoothScalarFields n):JetLp n:=
  (memLp_roundSupport (round_support n) (scalarNativeJet_continuous t (smoothScalar F))).toLp (scalarNativeJet t F.val)

theorem scalarNativeJetLp_ae (t:ℝ)(F:SmoothScalarFields n):
    scalarNativeJetLp t F=ᵐ[round n] scalarNativeJet t F.val:=MemLp.coeFn_toLp _

def scalarNativeJetLinear (n:ℕ)(t:ℝ):SmoothScalarFields n→ₗ[ℝ] JetLp n where
  toFun:=scalarNativeJetLp t
  map_add' U V:=by
    apply Lp.ext
    filter_upwards [scalarNativeJetLp_ae t (U+V),scalarNativeJetLp_ae t U,scalarNativeJetLp_ae t V,
      Lp.coeFn_add (scalarNativeJetLp t U) (scalarNativeJetLp t V)] with x hab ha hb hsum
    change scalarNativeJetLp t (U+V) x=(scalarNativeJetLp t U+scalarNativeJetLp t V) x
    rw [hab,hsum]
    change scalarNativeJet t (U.val+V.val) x=scalarNativeJetLp t U x+scalarNativeJetLp t V x
    rw [ha,hb]
    apply (WithLp.equiv 2 _).injective
    change (Real.sqrt t⁻¹*(U.val x+V.val x),gradS (U.val+V.val) x)=
      (Real.sqrt t⁻¹*U.val x+Real.sqrt t⁻¹*V.val x,gradS U.val x+gradS V.val x)
    rw [Moving.gradS_add (smoothScalar U) (smoothScalar V),mul_add]
    rfl
  map_smul' a V:=by
    apply Lp.ext
    filter_upwards [scalarNativeJetLp_ae t (a • V),scalarNativeJetLp_ae t V,
      Lp.coeFn_smul a (scalarNativeJetLp t V)] with x hab hv hsum
    change scalarNativeJetLp t (a • V) x=(a • scalarNativeJetLp t V) x
    rw [hab,hsum]
    change scalarNativeJet t (a • V.val) x=a • scalarNativeJetLp t V x
    rw [hv]
    apply (WithLp.equiv 2 _).injective
    change (Real.sqrt t⁻¹*(a*V.val x),gradS (a • V.val) x)=
      (a*(Real.sqrt t⁻¹*V.val x),a • gradS V.val x)
    rw [Moving.gradS_smul a (smoothScalar V)]
    congr 1 <;> ring

theorem scalarNativeJetLp_norm {t:ℝ}(ht:0≤t)(F:SmoothScalarFields n):
    ‖scalarNativeJetLp t F‖=Real.sqrt (scalarFirstEnergy t F.val):=by
  rw [←Real.sqrt_sq (norm_nonneg (scalarNativeJetLp t F)),Recovery.hilbert_Lp_normSq]
  apply congrArg Real.sqrt
  unfold scalarFirstEnergy
  apply integral_congr_ae
  filter_upwards [scalarNativeJetLp_ae t F] with x hx
  rw [hx,scalarNativeJet,WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt t⁻¹*F.val x‖^2+‖gradS F.val x‖^2 = _
  rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (inv_nonneg.mpr ht)]

def tensorScalarNativeLinear (n:ℕ)(t:ℝ):SmoothTensorFields n→ₗ[ℝ] JetLp n:=
  (scalarNativeJetLinear n t).comp (tensorScalarExtract n)

theorem tensorScalarNativeLinear_eq (n:ℕ)(t:ℝ)(V:SmoothTensorFields n):
    tensorScalarNativeLinear n t V=scalarNativeJetLp t (tensorScalarExtract n V):=rfl

theorem tensorScalarNativeLinear_bound (hn:0<n){t:ℝ}(ht:0<t)(V:SmoothTensorFields n):
    ‖tensorScalarNativeLinear n t V‖≤1*‖tensorSobolevJet n t V‖:=by
  rw [tensorScalarNativeLinear_eq,one_mul,scalarNativeJetLp_norm ht.le,tensorSobolevJet_norm ht.le]
  exact contraction hn ht.le (smoothTensor V)

set_option maxHeartbeats 4000000 in
theorem tensorScalarNativeJet_exists_aux (hn:0<n){t:ℝ}(ht:0<t):
    ∃ P:tensorSobolevSpace n t→L[ℝ] JetLp n,‖P‖≤1 ∧
      ∀ V:SmoothTensorFields n,P (tensorSobolevJet n t V)=tensorScalarNativeLinear n t V:=by
  exact dense_jet_operator_extension_to (D:=SmoothTensorFields n) (H:=tensorSobolevSpace n t)
    (K:=JetLp n) (tensorSobolevJet n t) (tensorSobolevJet_dense n t)
    (tensorScalarNativeLinear n t) zero_le_one (tensorScalarNativeLinear_bound hn ht)

theorem tensorScalarNativeJet_exists (hn:0<n){t:ℝ}(ht:0<t):
    ∃ P:tensorSobolevSpace n t→L[ℝ] JetLp n,‖P‖≤1 ∧
      ∀ V:SmoothTensorFields n,P (tensorSobolevJet n t V)=scalarNativeJetLp t (tensorScalarExtract n V):=by
  obtain ⟨P,hP,hEq⟩:=tensorScalarNativeJet_exists_aux hn ht
  refine ⟨P,hP,?_⟩
  intro V
  rw [hEq,tensorScalarNativeLinear_eq]

/-- Actual native scalar H¹ value and derivative extracted from the true
tensor jet, with operator norm at most one in the physical scaled norms. -/
def tensorScalarNativeJet (hn:0<n){t:ℝ}(ht:0<t):tensorSobolevSpace n t→L[ℝ] JetLp n:=
  (tensorScalarNativeJet_exists hn ht).choose

end YauGap.Components

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.ActualAnnulusChargeChange -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Moving Transfer InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

/-- Smooth representative of the difference of the two real heat
primitives divided by the common scale. -/
def scaledChargeAnnulus (n : ℕ) (l s : ℝ) (ρ p : Amb n → ℝ) : Amb n → ℝ :=
  fun x => s⁻¹ * chargeAnnulusPrimitive n l ρ p x

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.AnnulusWeakDual -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

def weakChargeCurrent (ρ : Amb n → ℝ) (A : Amb n → End n) (dp : Amb n → Amb n)
    (x : Amb n) : Amb n := ρ x • A x (dp x)

end YauGap.Recovery

end
end
