module
public import R587.ActualToeplitzAllEndpoints
public import R587.ActualTimeSets
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set
open scoped CStarAlgebra ComplexOrder ENNReal Topology
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

theorem circleProbability_setIntegral_angle {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    (S:Set ℝ)(hS:IsCompact S)(hSub:S⊆Ico 0 (2*Real.pi))(f:Circle→E)(hf:Continuous f):
    ∫ z in Circle.exp '' S,f z ∂circleProbability=(2*Real.pi)⁻¹ • ∫ t in S,f (Circle.exp t):=by
  have hM:MeasurableSet (Circle.exp '' S):=(hS.image Circle.exp.continuous).isClosed.measurableSet
  have hP:(Circle.exp ⁻¹' (Circle.exp '' S))∩Ico 0 (2*Real.pi)=S:=by
    ext t
    constructor
    · rintro ⟨ht,htb⟩
      obtain ⟨s,hs,hst⟩:=ht
      have he:=Circle.exp_injOn_Ico (a:=0) (b:=2*Real.pi) (by simp) (hSub hs) htb hst
      exact he ▸ hs
    · intro ht
      exact ⟨⟨t,ht,rfl⟩,hSub ht⟩
  unfold circleProbability
  rw [←restrict_Ico_eq_restrict_Ioc,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    setIntegral_map hM hf.aestronglyMeasurable Circle.exp.continuous.measurable.aemeasurable,Measure.restrict_restrict
      (hM.preimage Circle.exp.continuous.measurable),hP]

def physicalToeplitzMatrix (S:Set ℝ)(f:C(Circle,A)):CStarMatrix (Fin k) (Fin k) A:=
  toeplitzRestricted (Circle.exp '' S) f

theorem physicalToeplitzMatrix_entry (S:Set ℝ)(hS:IsCompact S)(hSub:S⊆Ico 0 (2*Real.pi))
    (f:C(Circle,A))(i j:Fin k):
    physicalToeplitzMatrix S f i j=(2*Real.pi)⁻¹ • ∫ t in S,toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t) • f (Circle.exp t) :=by
  unfold physicalToeplitzMatrix
  rw [toeplitzRestricted_apply _ (hS.image Circle.exp.continuous).isClosed.measurableSet,
    circleProbability_setIntegral_angle S hS hSub (fun z=>circleMode ((j:ℤ)-(i:ℤ)) z•f z) ((circleMode ((j:ℤ)-(i:ℤ))).continuous.smul f.continuous)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by
    have he:circleMode ((j:ℤ)-(i:ℤ)) (Circle.exp t)=toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t):=by
      rw [circleMode_apply,Circle.coe_exp,←Complex.exp_intCast_mul]
      unfold toeplitzPhase
      congr 1
      push_cast
      ring
    dsimp only
    rw [he]

theorem physicalToeplitzMatrix_p (τ:ComplexTracialState A)(hk:0<k)(S:Set ℝ)(hS:IsCompact S)(hne:S.Nonempty)
    (hSub:S⊆Ico 0 (2*Real.pi))(f:C(Circle,A)){p:ℝ}(hp:1≤p):
    freeTracialNorm (matrixTracialState τ hk).realTrace (physicalToeplitzMatrix S f) p≤
      ((2*Real.pi)⁻¹*(∫ t in S,freeMoment τ.realTrace (star (f (Circle.exp t))*f (Circle.exp t)) (p/2)))^(1/p):=by
  unfold physicalToeplitzMatrix
  have hC:Continuous (fun z=>freeMoment τ.realTrace (star (f z)*f z) (p/2)):=
    (freeMoment_square_continuous τ (by linarith:0<p/2)).comp f.continuous
  have hEq:=circleProbability_setIntegral_angle S hS hSub _ hC
  change (∫ z in Circle.exp '' S,freeMoment τ.realTrace (star (f z)*f z) (p/2) ∂circleProbability)=_ at hEq
  rcases eq_or_lt_of_le hp with h1|hp'
  · subst p
    have H:=actual_restricted_toeplitz_contraction_one τ hk (Circle.exp '' S) (hS.image Circle.exp.continuous).isClosed (hne.image _ ) f
    rw [hEq] at H
    simpa using H
  · have H:=actual_restricted_toeplitz_contraction τ hk (Circle.exp '' S) (hS.image Circle.exp.continuous).isClosed (hne.image _) f hp'
    rw [hEq] at H
    simpa only [smul_eq_mul] using H

theorem physicalToeplitzMatrix_infinity (hk:0<k)(S:Set ℝ)(hS:IsCompact S)(hne:S.Nonempty)
    (f:C(Circle,A)){C:ℝ}(hC:0≤C)(hf:∀t∈S,‖f (Circle.exp t)‖≤C):
    ‖physicalToeplitzMatrix (k:=k) S f‖≤C:=by
  apply actual_restricted_toeplitz_infinity hk (Circle.exp '' S) (hS.image Circle.exp.continuous).isClosed (hne.image _) f hC
  rintro _ ⟨t,ht,rfl⟩
  exact hf t ht

end R587
