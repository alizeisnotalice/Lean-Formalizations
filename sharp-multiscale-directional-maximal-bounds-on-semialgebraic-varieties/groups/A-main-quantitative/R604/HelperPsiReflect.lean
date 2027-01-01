module
public import R604.HelperAugmentedPsiBoundary
public import R604.HelperSignMarkerTransport
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform Metric
open scoped ENNReal Topology InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

def psiReflectionSign {s:ℕ}(p:Fin s→Bool)(i:Fin s):ℝ:=if p i then 1 else -1

theorem psiReflectionSign_abs {s:ℕ}(p:Fin s→Bool)(i:Fin s):|psiReflectionSign p i|=1:=by
  unfold psiReflectionSign;split <;> norm_num

def psiReflection {s:ℕ}(p:Fin s→Bool):Ambient s→L[ℝ] Ambient s:=
  jointPsiLinearMap (fun i=>psiReflectionSign p i • jointCoord s i)

theorem psiReflection_coord {s:ℕ}(p:Fin s→Bool)(y:Ambient s)(i:Fin s):
    psiReflection p y i=psiReflectionSign p i*y i:=by
  rw [psiReflection,jointPsiLinearMap_coord]
  simp [jointCoord_apply]

theorem psiReflection_norm {s:ℕ}(p:Fin s→Bool)(y:Ambient s):‖psiReflection p y‖=‖y‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [psiReflection_coord,mul_pow,←sq_abs (psiReflectionSign p i),psiReflectionSign_abs,one_pow,one_mul]

def psiReflectPacket {s:ℕ}(Ψ:AmbientPacket s)(p:Fin s→Bool)(hΨ:JointPsiUnitSupport Ψ):AmbientPacket s:=
  (show HasCompactSupport (fun y=>Ψ (psiReflection p y)) from by
    apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Ambient s) ((s:ℝ)+1)) (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have H:=hΨ (psiReflection p y) hy
    have hbound:∀i,|y i|≤1:=by
      intro i
      simpa [psiReflection_coord,abs_mul,psiReflectionSign_abs] using H i
    rw [mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _≤∑_:Fin s,(1:ℝ):=Finset.sum_le_sum fun i _=>by rw [←sq_abs];nlinarith [hbound i,abs_nonneg (y i)]
      _=(s:ℝ):=by simp
      _≤((s:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) s]
    ).toSchwartzMap ((Ψ.smooth ⊤).comp (psiReflection p).contDiff)

theorem psiReflectPacket_apply {s:ℕ}(Ψ:AmbientPacket s)(p:Fin s→Bool)(hΨ:JointPsiUnitSupport Ψ)(y:Ambient s):
    psiReflectPacket Ψ p hΨ y=Ψ (psiReflection p y):=rfl

theorem psiReflectPacket_unit {s:ℕ}(Ψ:AmbientPacket s)(p:Fin s→Bool)(hΨ:JointPsiUnitSupport Ψ):
    JointPsiUnitSupport (psiReflectPacket Ψ p hΨ):=by
  intro y hy i
  have H:=hΨ (psiReflection p y) hy i
  simpa [psiReflection_coord,abs_mul,psiReflectionSign_abs] using H

theorem psiReflection_scaled {s:ℕ}(a:Fin s→ℝ):
    ∀i,psiReflectionSign (fun j=>decide (0≤a j)) i*|a i|=a i:=by
  intro i
  by_cases h:0≤a i
  · simp [psiReflectionSign,h,abs_of_nonneg h]
  · simp [psiReflectionSign,h,abs_of_nonpos (not_le.mp h).le]

end
end R604
