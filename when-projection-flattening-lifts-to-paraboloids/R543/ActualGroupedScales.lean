module

public import R543.ActualGroupedLocal

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Literal finite group at one physical scale, with positive measures and
actual affine maps. All hypotheses are the manuscript's decomposition,
not a Fourier conclusion for the target. -/
structure ActualGroupAt {d:ℕ}(μ:Measure (EVec d))(b:ℕ)(u a B D C c:ℝ) where
  G:Measure (EVec d)
  E:Measure (EVec d)
  Gfinite:IsFiniteMeasure G
  Efinite:IsFiniteMeasure E
  split:measurePower μ b=G+E
  errorMass:E.real univ≤C*u^a
  n:ℕ
  coeff:Fin n→ℝ
  nonneg:∀i,0≤coeff i
  coeffBound:∑i,coeff i≤C*u^(-B)
  ν:Fin n→Measure (EVec d)
  prob:∀i,IsProbabilityMeasure (ν i)
  A:Fin n→(EVec d →L[ℝ] EVec d)
  v:Fin n→EVec d
  normBound:∀i,‖A i‖≤C
  detBound:∀i,c*u^D≤|LinearMap.det (A i).toLinearMap|
  domination:G≤groupedPositiveSum Finset.univ coeff (fun i=>affineMeasure (ν i) (v i) (A i))

def groupKappa (ε B D:ℝ)(h:ℕ):ℝ := ε/(2*(1+2*B*(h:ℝ)+D))

def groupCount (d h:ℕ)(a κ:ℝ):ℕ := h+⌈(d:ℝ)/(2*a*κ)⌉₊

theorem groupKappa_pos {ε B D:ℝ}(hε:0<ε)(hB:0≤B)(hD:0≤D)(h:ℕ):
    0<groupKappa ε B D h := by
  unfold groupKappa
  positivity

theorem group_loss_exponent {ε B D:ℝ}(hε:0<ε)(hB:0≤B)(hD:0≤D)(h:ℕ):
    ε/2+groupKappa ε B D h*(2*B*(h:ℝ)+D)≤ε := by
  let X:=2*B*(h:ℝ)+D
  have hX:0≤X:=by unfold X;positivity
  have hDen:0<2*(1+X):=by positivity
  unfold groupKappa
  rw [show 1+2*B*(h:ℝ)+D=1+X by unfold X;ring]
  change ε/2+ε/(2*(1+X))*X≤ε
  have hh : ε/(2*(1+X))*X ≤ ε/2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hDen).mpr
    nlinarith
  linarith

theorem group_error_exponent (d h:ℕ){a κ:ℝ}(ha:0<a)(hκ:0<κ):
    (d:ℝ)≤κ*a*(2*(groupCount d h a κ:ℝ)) := by
  have hp:0<2*a*κ:=by positivity
  have hh:=Nat.le_ceil ((d:ℝ)/(2*a*κ))
  have hh':(d:ℝ)≤(⌈(d:ℝ)/(2*a*κ)⌉₊:ℝ)*(2*a*κ):=(div_le_iff₀ hp).mp hh
  unfold groupCount
  push_cast
  nlinarith [show 0≤(h:ℝ)*(a*κ) by positivity]

theorem groupCount_ge (d h:ℕ)(a κ:ℝ):h≤groupCount d h a κ:=Nat.le_add_right _ _

/-- Exact compact-frequency moment of an actual affine group,
using only the paper's determinant and operator-norm assumptions. -/
theorem actual_group_affine_bound {d:ℕ}(ν:Measure (EVec d))[IsFiniteMeasure ν]
    (v:EVec d)(A:EVec d →L[ℝ] EVec d){u C c D η Q R:ℝ}
    (hu:0<u)(hC:1≤C)(hc:0<c)(hDet:c*u^D≤|LinearMap.det A.toLinearMap|)
    (hA:‖A‖≤C)(hη:0≤η)(hQ:0≤Q)(hR:1≤R)(h:ℕ)
    (hMom:∀r≥1,ballFourierMoment ν (2*h) r≤Q*r^η):
    (∫ξ,‖fourierMeasure (affineMeasure ν v A) ξ‖^(2*h) ∂positiveFrequency d R)
      ≤ ((2:ℝ)^d*c⁻¹*Q*(4*C)^η)*u^(-D)*R^η := by
  have hUp:0<R:=lt_of_lt_of_le zero_lt_one hR
  have hdetp:0< |LinearMap.det A.toLinearMap| :=(mul_pos hc (Real.rpow_pos_of_pos hu _)).trans_le hDet
  have hdet:LinearMap.det A.toLinearMap≠0:=fun hz=>by simp [hz] at hdetp
  have hCR:1≤C*(4*R):=by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hR)]
  have hJac:|(LinearMap.det A.toLinearMap)⁻¹| ≤c⁻¹*u^(-D) :=by
    rw [abs_inv,Real.rpow_neg hu.le,←mul_inv]
    exact inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hu _)) hDet
  calc
    _ ≤ (2:ℝ)^d*ballFourierMoment (affineMeasure ν v A) (2*h) (4*R):=
      positiveFrequency_moment_upper _ _ hUp
    _ ≤ (2:ℝ)^d*(|(LinearMap.det A.toLinearMap)⁻¹| * ballFourierMoment ν (2*h) (C*(4*R))) := by
      exact mul_le_mul_of_nonneg_left (affineMeasure_ball_moment ν v A hdet (by positivity) hA _) (by positivity)
    _ ≤ (2:ℝ)^d*((c⁻¹*u^(-D))*(Q*(C*(4*R))^η)) :=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul hJac (hMom _ hCR) _ (by positivity)
      unfold ballFourierMoment
      exact integral_nonneg (fun _=>by positivity)
    _ = _ :=by
      rw [show C*(4*R)=4*C*R by ring,Real.mul_rpow (by positivity) hUp.le]
      ring

end
end R543.Actual
