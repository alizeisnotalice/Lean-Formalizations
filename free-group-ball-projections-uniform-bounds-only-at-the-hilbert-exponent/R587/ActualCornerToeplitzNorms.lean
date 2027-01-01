module
public import R587.ActualCornerProductTime
public import R587.ActualToeplitzVolumeNorm
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory
open scoped CStarAlgebra ComplexOrder ENNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

def paperCornerAlpha (M:ℕ)(hM:0<M)(i:ℕ):ℝ:=cornerPaperCenter M hM i+Real.pi/2
def paperCornerBeta (M:ℕ)(hM:0<M)(i:ℕ):ℝ:=cornerPaperCenter M hM i-Real.pi/2

def cornerTestTime {k:ℕ}(M:ℕ)(hM:0<M)(D:SmallRadialProjection k)(c:ℕ):C(Circle,CornerType (paperProjection (M^4) D)):=
  paperWaveCenteredTime D ((cornerPaperH M)^2) (paperCornerAlpha M hM) (paperCornerBeta M hM) c

theorem cornerTestTime_angle {M k:ℕ}(hM:1000≤M)(D:SmallRadialProjection k)(c:ℕ)(t:ℝ):
    cornerTestTime M (by omega) D c (Circle.exp t)=toeplitzPhase (-(c:ℝ)*t)•cornerPaperProduct M (by omega) D t:=by
  have hh:=cornerPaperH_pos (by omega:0<M)
  have hh1:=cornerPaperH_small hM
  unfold cornerTestTime
  rw [paperWaveCenteredTime_angle D (by positivity) (by nlinarith [sq_nonneg (cornerPaperH M-1/1000)])]
  rfl

theorem cornerPaperI_time {M:ℕ}(hM:1000≤M):
    IsCompact (paperTimeI (cornerPaperH M)) ∧ (paperTimeI (cornerPaperH M)).Nonempty ∧
      paperTimeI (cornerPaperH M)⊆Ico 0 (2*Real.pi):=by
  have hh:=cornerPaperH_pos (by omega:0<M)
  have hh1:=cornerPaperH_small hM
  refine ⟨isCompact_Icc,⟨0,⟨le_rfl,hh.le⟩⟩,?_⟩
  intro t ht
  exact ⟨ht.1,by linarith [ht.2,Real.pi_gt_three]⟩

theorem cornerPaperJ_time {M:ℕ}(hM:1000≤M){κ:ℝ}(hκ:0<κ)(hκ1:κ<1/2):
    IsCompact (paperTimeJ M (cornerPaperH M) κ) ∧ (paperTimeJ M (cornerPaperH M) κ).Nonempty ∧
      paperTimeJ M (cornerPaperH M) κ⊆Ico 0 (2*Real.pi):=by
  have hM':0<M:=by omega
  have hh:=cornerPaperH_pos hM'
  have hh1:=cornerPaperH_small hM
  refine ⟨isCompact_iUnion (fun _=>isCompact_Icc),?_,?_⟩
  · let j:Fin M:=⟨0,hM'⟩
    refine ⟨paperTimeCenter M (cornerPaperH M) j,mem_iUnion.mpr ⟨j,?_⟩⟩
    unfold paperTimeJPiece
    have h:=mul_nonneg hκ.le (paperTimeDelta_pos hM' hh).le
    exact ⟨by linarith,by linarith⟩
  · intro t ht
    have H:=paperTimeJ_subset hM' hh hκ1.le ht
    exact ⟨by linarith [H.1,hh],by linarith [H.2,Real.pi_gt_three]⟩

theorem actual_corner_Toeplitz_test_norms {p κ:ℝ}(hp:2<p)(hp4:p≤4)(hκ:0<κ)(hκ1:κ≤1/64):
    ∃C:ℝ,0<C∧∀M k:ℕ,∀hM:1000≤M,∀D:SmallRadialProjection k,∀hk:0<k,M^2≤k→∀c:ℕ,
      freeTracialNorm (matrixTracialState (paperCornerTrace (M^4) D) hk).realTrace
        (physicalToeplitzMatrix (paperTimeI (cornerPaperH M)) (cornerTestTime M (by omega) D c)) p
          ≤(cornerPaperH M)^(1/p)*C ∧
      freeTracialNorm (matrixTracialState (paperCornerTrace (M^4) D) hk).realTrace
        (physicalToeplitzMatrix (paperTimeJ M (cornerPaperH M) κ) (cornerTestTime M (by omega) D c)) (p/(p-1))
          ≤(cornerPaperH M)^(1/(p/(p-1)))*(C*(M:ℝ)^(1/p-1/2)):=by
  obtain ⟨C,hC,H⟩:=actual_corner_product_time_norms hp hp4 hκ hκ1
  refine ⟨C,hC,?_⟩
  intro M k hM D hk hK c
  let h:=cornerPaperH M
  let q:=p/(p-1)
  have hq:1≤q:=(le_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hh:=cornerPaperH_pos (by omega:0<M)
  have hh1:=cornerPaperH_small hM
  obtain ⟨hI,hnI,hsI⟩:=cornerPaperI_time hM
  obtain ⟨hJ,hnJ,hsJ⟩:=cornerPaperJ_time hM hκ (by linarith)
  have hScale:0≤(2*Real.pi)⁻¹:=by positivity
  have hScale1:(2*Real.pi)⁻¹≤1:=(inv_le_one₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hVolI:volume.real (paperTimeI h)=h:=by unfold paperTimeI;rw [Real.volume_real_Icc_of_le hh.le,sub_zero]
  have hVolJ:volume.real (paperTimeJ M h κ)=2*κ*h:=paperTimeJ_real (by omega) hh hκ.le (by linarith)
  constructor
  · have hT:=physicalToeplitzMatrix_of_pointwise_norm_volume (paperCornerTrace (M^4) D) hk _ hI hnI hsI
        (cornerTestTime M (by omega) D c) (by linarith:1≤p) hC.le (fun t ht=>by
          rw [cornerTestTime_angle hM,freeTracialNorm_phase _ _ (toeplitzPhase_norm _)]
          exact (H M k hM D hK t).2.1 ht)
    refine hT.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ?_ ?_ (by positivity:0≤1/p)) hC.le)
    · exact mul_nonneg hScale measureReal_nonneg
    · rw [hVolI];exact mul_le_of_le_one_left hh.le hScale1
  · have hB:0≤C*(M:ℝ)^(1/p-1/2):=by positivity
    have hT:=physicalToeplitzMatrix_of_pointwise_norm_volume (paperCornerTrace (M^4) D) hk _ hJ hnJ hsJ
        (cornerTestTime M (by omega) D c) hq hB (fun t ht=>by
          rw [cornerTestTime_angle hM,freeTracialNorm_phase _ _ (toeplitzPhase_norm _)]
          exact (H M k hM D hK t).2.2 ht)
    refine hT.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ?_ ?_ (by positivity:0≤1/q)) hB)
    · exact mul_nonneg hScale measureReal_nonneg
    · rw [hVolJ]
      calc
        _≤2*κ*h:=mul_le_of_le_one_left (by positivity) hScale1
        _≤h:=mul_le_of_le_one_left hh.le (by linarith)

end PaperGenerator
end R587
