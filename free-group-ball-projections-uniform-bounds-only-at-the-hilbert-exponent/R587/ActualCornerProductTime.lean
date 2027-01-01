module
public import R587.ActualCornerFactorTime
public import R587.ActualCircleBallNorms
@[expose] public section
noncomputable section
namespace R587
open Set Complex
open scoped CStarAlgebra ComplexOrder
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

theorem circleMode_exp_int (m:ℤ)(t:ℝ):
    circleMode m (Circle.exp t)=toeplitzPhase ((m:ℝ)*t):=by
  rw [circleMode_apply,Circle.coe_exp,←Complex.exp_intCast_mul]
  unfold toeplitzPhase
  congr 1
  push_cast
  ring

namespace PaperGenerator
variable {n k:ℕ}

def paperWaveTime (D:SmallRadialProjection k)(δ:ℝ)(α β:ℕ→ℝ):C(Circle,CornerType (paperProjection n D)):=
  freePrefixProduct (fun i=>cornerFactorTime (cornerPaperRadial n D i) (cornerSigma ((k:ℝ)⁻¹)) δ (α i) (β i)) n

theorem paperWaveTime_angle (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(t:ℝ):
    paperWaveTime (n:=n) D δ α β (Circle.exp t)=paperWaveProduct (n:=n) D δ α β t:=by
  have hσ:=cornerSigma_nonneg (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  have hσ1:=cornerSigma_lt_one (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  unfold paperWaveTime paperWaveProduct
  have H:∀j≤n,freePrefixProduct (fun i=>cornerFactorTime (cornerPaperRadial n D i) (cornerSigma ((k:ℝ)⁻¹)) δ (α i) (β i)) j (Circle.exp t)=
    freePrefixProduct (fun i=>cornerWaveOperator (cornerPaperRadial n D i) (cornerSigma ((k:ℝ)⁻¹)) δ (α i) (β i) t) j:=by
    intro j
    induction j with
    | zero=>intro; rfl
    | succ j ih=>
      intro hj
      simp only [freePrefixProduct,ContinuousMap.mul_apply,ih (Nat.le_of_succ_le hj)]
      have hA:IsSelfAdjoint (cornerPaperRadial n D j):=actualCornerRadial_selfadjoint _ _ _ _
      have hS:spectrum ℝ (cornerPaperRadial n D j)⊆Icc (-1) 1:=actual_paper_corner_spectrum D (by omega : j<n)
      rw [cornerFactorTime_angle hA hS hσ hσ1.le hδ (by linarith)]
  exact H n le_rfl

def paperWaveCenteredTime (D:SmallRadialProjection k)(δ:ℝ)(α β:ℕ→ℝ)(c:ℕ):C(Circle,CornerType (paperProjection n D)):=
  ⟨fun z=>circleMode (-(c:ℤ)) z • paperWaveTime (n:=n) D δ α β z,
    (circleMode (-(c:ℤ))).continuous.smul (paperWaveTime (n:=n) D δ α β).continuous⟩

theorem paperWaveCenteredTime_angle (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(c:ℕ)(t:ℝ):
    paperWaveCenteredTime (n:=n) D δ α β c (Circle.exp t)=toeplitzPhase (-(c:ℝ)*t)•paperWaveProduct (n:=n) D δ α β t:=by
  change circleMode (-(c:ℤ)) (Circle.exp t) • paperWaveTime (n:=n) D δ α β (Circle.exp t)=_
  rw [circleMode_exp_int,paperWaveTime_angle D hδ hδ1]
  push_cast
  rfl

end PaperGenerator
end R587
