module
public import R587.ActualCircleBallMatrix
public import R587.ActualCircleProductNorms
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory
open scoped CStarAlgebra ComplexOrder ENNReal
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeTracialNorm_phase (τ:ComplexTracialState A)(X:A){z:ℂ}(hz:‖z‖=1)(p:ℝ):
    freeTracialNorm τ.realTrace (z•X) p=freeTracialNorm τ.realTrace X p:=by
  unfold freeTracialNorm freeMoment
  have hc:star z*z=1:=by
    change (starRingEnd ℂ) z*z=1
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz]
    norm_num
  rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hc,one_smul]

theorem freeTracialNorm_pos_power (τ:ComplexTracialState A)(X:A){p:ℝ}(hp:0<p):
    (freeTracialNorm τ.realTrace X p)^p=freeMoment τ.realTrace (star X*X) (p/2):=by
  unfold freeTracialNorm
  rw [←Real.rpow_mul (freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity)),
    one_div_mul_cancel hp.ne',Real.rpow_one]

theorem physicalToeplitzMatrix_of_pointwise_norm (τ:ComplexTracialState A){k:ℕ}(hk:0<k)
    (S:Set ℝ)(hS:IsCompact S)(hne:S.Nonempty)(hSub:S⊆Ico 0 (2*Real.pi))(f:C(Circle,A)){p C:ℝ}
    (hp:1≤p)(hC:0≤C)(hNorm:∀t∈S,freeTracialNorm τ.realTrace (f (Circle.exp t)) p≤C):
    freeTracialNorm (matrixTracialState τ hk).realTrace (physicalToeplitzMatrix S f) p≤C:=by
  have hP:0<p:=by linarith
  have hCfun:Continuous (fun t:ℝ=>freeMoment τ.realTrace (star (f (Circle.exp t))*f (Circle.exp t)) (p/2)):=
    (freeMoment_square_continuous τ (by positivity:0<p/2)).comp (f.continuous.comp Circle.exp.continuous)
  have hI:=hCfun.continuousOn.integrableOn_compact (μ:=volume) hS
  have hI':IntegrableOn (fun _ :ℝ=>C^p) S:=(continuous_const.continuousOn.integrableOn_compact (μ:=volume) hS)
  have hle:∀t∈S,freeMoment τ.realTrace (star (f (Circle.exp t))*f (Circle.exp t)) (p/2)≤C^p:=by
    intro t ht
    rw [←freeTracialNorm_pos_power τ _ hP]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity)) _) (hNorm t ht) hP.le
  have H:=setIntegral_mono_on hI hI' hS.isClosed.measurableSet hle
  rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at H
  have hVol:volume.real S≤2*Real.pi:=by
    apply (measureReal_mono hSub (by rw [Real.volume_Ico];exact ENNReal.ofReal_ne_top)).trans
    rw [Real.volume_real_Ico_of_le (by positivity),sub_zero]
  have hScale:0≤(2*Real.pi)⁻¹:=by positivity
  have hB:(2*Real.pi)⁻¹*(∫t in S,freeMoment τ.realTrace (star (f (Circle.exp t))*f (Circle.exp t)) (p/2))≤C^p:=by
    calc
      _≤(2*Real.pi)⁻¹*(volume.real S*C^p):=mul_le_mul_of_nonneg_left H hScale
      _≤(2*Real.pi)⁻¹*((2*Real.pi)*C^p):=by gcongr
      _=_:=by field_simp [Real.pi_ne_zero]
  apply (physicalToeplitzMatrix_p τ hk S hS hne hSub f hp).trans
  have hNonneg:0≤(2*Real.pi)⁻¹*(∫t in S,freeMoment τ.realTrace (star (f (Circle.exp t))*f (Circle.exp t)) (p/2)):=by
    apply mul_nonneg hScale
    exact integral_nonneg (fun _=>freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity))
  calc
    _≤(C^p)^(1/p):=Real.rpow_le_rpow hNonneg hB (by positivity)
    _=C:=by rw [←Real.rpow_mul hC,mul_one_div_cancel hP.ne',Real.rpow_one]

theorem circlePaperZ_norm (M:ℕ)(hM:0<M)(t:ℝ){p:ℝ}(hp:0<p):
    freeTracialNorm groupVNRealTrace (circlePaperZ M hM (Circle.exp t)) p=
      freeTracialNorm groupVNRealTrace (circlePaperProduct M hM t) p:=by
  rw [circlePaperZ_angle]
  change freeTracialNorm groupVNComplexTrace.realTrace _ _=freeTracialNorm groupVNComplexTrace.realTrace _ _
  rw [freeTracialNorm_phase groupVNComplexTrace _ (by rw [norm_pow,toeplitzPhase_norm,one_pow]),
    tracialNorm_mul_unitary _ _ _ hp]

theorem circlePaperI_time (M:ℕ)(hM:0<M):
    IsCompact (paperTimeI circlePaperH) ∧ (paperTimeI circlePaperH).Nonempty ∧
      paperTimeI circlePaperH⊆Ico 0 (2*Real.pi):=by
  refine ⟨isCompact_Icc,⟨0,by unfold paperTimeI circlePaperH;norm_num⟩,?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩:=ht
  exact ⟨h₁,by unfold circlePaperH at h₂;linarith [Real.pi_gt_three]⟩

theorem circlePaperJ_time (M:ℕ)(hM:0<M){κ:ℝ}(hκ:0<κ)(hκ1:κ<1/2):
    IsCompact (paperTimeJ M circlePaperH κ) ∧ (paperTimeJ M circlePaperH κ).Nonempty ∧
      paperTimeJ M circlePaperH κ⊆Ico 0 (2*Real.pi):=by
  refine ⟨isCompact_iUnion (fun _=>isCompact_Icc),?_,?_⟩
  · let j:Fin M:=⟨0,hM⟩
    refine ⟨paperTimeCenter M circlePaperH j,mem_iUnion.mpr ⟨j,?_⟩⟩
    unfold paperTimeJPiece
    have h:=mul_nonneg hκ.le (paperTimeDelta_pos hM (show 0<circlePaperH by unfold circlePaperH;norm_num)).le
    exact ⟨by linarith,by linarith⟩
  · intro t ht
    have H:=paperTimeJ_subset hM (show 0<circlePaperH by unfold circlePaperH;norm_num) hκ1.le ht
    unfold circlePaperH at H
    exact ⟨by linarith [H.1],by linarith [H.2,Real.pi_gt_three]⟩

theorem actual_circle_Toeplitz_test_norms {p:ℝ}(hp:2<p)(hp4:p≤4){κ:ℝ}(hκ:0<κ)(hκ1:κ≤1/64):
    ∃C:ℝ,0<C∧∀M:ℕ,∀hM:0<M,∀k:ℕ,∀hk:0<k,
      freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace
        (physicalToeplitzMatrix (paperTimeI circlePaperH) (circlePaperZ M hM)) p≤C ∧
      freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace
        (physicalToeplitzMatrix (paperTimeJ M circlePaperH κ) (circlePaperZ M hM)) (p/(p-1))≤C*(M:ℝ)^(1/p-1/2):=by
  obtain ⟨C,hC,H⟩:=actual_circle_product_time_norms hp hp4 hκ hκ1
  have hq:1≤p/(p-1):=(le_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  refine ⟨C,hC,?_⟩
  intro M hM k hk
  obtain ⟨hI,hnI,hsI⟩:=circlePaperI_time M hM
  obtain ⟨hJ,hnJ,hsJ⟩:=circlePaperJ_time M hM hκ (by linarith)
  constructor
  · apply physicalToeplitzMatrix_of_pointwise_norm groupVNComplexTrace hk _ hI hnI hsI _ (by linarith:1≤p) hC.le
    intro t ht
    rw [show groupVNComplexTrace.realTrace=groupVNRealTrace from rfl,circlePaperZ_norm M hM t (by linarith)]
    exact (H M hM t).2.1 ht
  · apply physicalToeplitzMatrix_of_pointwise_norm groupVNComplexTrace hk _ hJ hnJ hsJ _ hq (by positivity)
    intro t ht
    rw [show groupVNComplexTrace.realTrace=groupVNRealTrace from rfl,circlePaperZ_norm M hM t (by linarith)]
    exact (H M hM t).2.2 ht

end R587
