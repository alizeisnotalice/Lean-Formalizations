module
public import Gap.Paper.FixedRankIsometry
public import Gap.Geometry.TensorHeatCovariance
public import Gap.Selection.RotationTensorTangentProjection

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1600000
variable {n k:ℕ}

theorem fixedRankRotationHeat_semigroup (hn : 0 < n) (s t : NNReal)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    fixedRankRotationHeat hn (s+t) V x = fixedRankRotationHeat hn t (fixedRankRotationHeat hn s V) x := by
  let μ := tensorHeatLaw n hn s
  let ν := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn s
  let : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let : SFinite μ := inferInstance
  let : SFinite ν := inferInstance
  have he : tensorHeatLaw n hn (s+t) = μ ∗ₘ ν := rotationHeatProbability_convolution
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (show 0 < (n : ℝ) by exact_mod_cast hn) s t
  have hC (y : Amb n) : Continuous (fun g : TensorRotationGroup n => rotateFixedRank g V y) := by
    let I : TensorRotationGroup n → Amb n × TensorRotationGroup n := fun g => (y,g)
    let W : Amb n × TensorRotationGroup n → FixedRank n k := fun p => rotateFixedRank p.2 V p.1
    change Continuous (W ∘ I)
    exact (rotateFixedRank_joint_continuous hV).comp
      (show Continuous I from continuous_const.prodMk continuous_id)
  have hi : Integrable (fun g : TensorRotationGroup n => rotateFixedRank g V x) (μ ∗ₘ ν) := by
    rw [← he]
    exact (hC x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold fixedRankRotationHeat
  rw [he,integral_mconv hi]
  let F := fun p : TensorRotationGroup n × TensorRotationGroup n => rotateFixedRank (p.1*p.2) V x
  have hF : Continuous F := (hC x).comp continuous_mul
  have hFn : Integrable F (μ.prod ν) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ h, ∫ g, F (h,g) ∂ν ∂μ) = _
  rw [integral_integral_swap hFn]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change (∫ h, rotateFixedRank (h*g) V x ∂μ) =
    fixedRankPullback (g : End n) (∫ h, rotateFixedRank h V ((g : End n) x) ∂μ)
  have hi' : Integrable (fun h : TensorRotationGroup n => rotateFixedRank h V ((g : End n) x)) μ :=
    (hC _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← (fixedRankPullback (g : End n)).integral_comp_comm hi']
  apply integral_congr_ae
  exact ae_of_all _ fun h => (rotateFixedRank_comp g h V x).symm


/-- Actual simultaneous projection on all covariant slots. -/
def TangentFixedRank (V:Amb n→FixedRank n k):Prop:=
  ∀x,‖x‖=Real.sqrt n→fixedRankPullback (proj x) (V x)=V x

theorem fixedRankProject_idempotent (hn:0<n){x:Amb n}(hx:‖x‖=Real.sqrt n)(V:FixedRank n k):
    fixedRankPullback (proj x) (fixedRankPullback (proj x) V)=fixedRankPullback (proj x) V:=by
  rw [fixedRankPullback_comp]
  have he:proj x*proj x=proj x:=by ext1 u;exact proj_idempotent hn hx u
  rw [he]

theorem rotateFixedRank_tangent {V:Amb n→FixedRank n k}
    (hV:TangentFixedRank V)(g:TensorRotationGroup n):TangentFixedRank (rotateFixedRank g V):=by
  intro x hx
  unfold rotateFixedRank
  rw [fixedRankPullback_comp]
  have he:(g:End n)*proj x=proj ((g:End n) x)*(g:End n):=by
    ext1 u
    exact (proj_rotate g x u).symm
  rw [he,←fixedRankPullback_comp,hV _ ((Unitary.norm_map g x).trans hx)]

theorem fixedRankRotationHeat_tangent (hn:0<n)(t:NNReal){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(hT:TangentFixedRank V):TangentFixedRank (fixedRankRotationHeat hn t V):=by
  intro x hx
  let μ:=tensorHeatLaw n hn t
  let : IsFiniteMeasure μ:=⟨by rw [measure_univ];exact ENNReal.one_lt_top⟩
  let I : TensorRotationGroup n → Amb n × TensorRotationGroup n := fun g => (x,g)
  let W : Amb n × TensorRotationGroup n → FixedRank n k := fun p => rotateFixedRank p.2 V p.1
  have hC:Continuous (W ∘ I):=(rotateFixedRank_joint_continuous hV).comp
    (show Continuous I from continuous_const.prodMk continuous_id)
  have hi:Integrable (fun g:TensorRotationGroup n=>rotateFixedRank g V x) μ:=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change fixedRankPullback (proj x) (∫g,rotateFixedRank g V x∂μ)=∫g,rotateFixedRank g V x∂μ
  rw [←(fixedRankPullback (proj x)).integral_comp_comm hi]
  exact integral_congr_ae (ae_of_all _ fun g=>rotateFixedRank_tangent hT g x hx)

end YauGap.Geometry
