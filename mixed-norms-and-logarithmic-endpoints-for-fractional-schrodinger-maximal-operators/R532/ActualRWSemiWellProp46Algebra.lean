module
public import R532.ActualRWSemiWellIncidencePrune

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Final genuine algebra of the semi-well-spaced incidence argument:
the three original alternatives, with explicit refinement loss. -/
theorem rwProp46_three_alternatives {P M a T K C δ ε:ℝ}
    (hP:0<P)(hM:0<M)(ha:0<a)(hT:0<T)(hK:0<K)(hC:0<C)
    (hδ:0<δ)(hLower:P*M≤K*a*T)
    (hAlt:a≤1 ∨ a≤δ^(1-2*ε)*P ∨ T≤C*P^2/a^3*δ^(-5*ε)):
    P*M/K≤T ∨ M/(K*δ^(1-2*ε))≤T ∨
      Real.sqrt P*M*Real.sqrt M/(K*Real.sqrt (C*K*δ^(-5*ε)))≤T:=by
  rcases hAlt with h|h|h
  · left
    apply (div_le_iff₀ hK).2
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hK.le) hT.le
    linarith only [hLower,H]
  · right;left
    have hd:0<δ^(1-2*ε):=Real.rpow_pos_of_pos hδ _
    apply (div_le_iff₀ (mul_pos hK hd)).2
    apply le_of_mul_le_mul_left _ hP
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hK.le) hT.le
    nlinarith only [hLower,H]
  · right;right
    let D:=δ^(-5*ε)
    let Z:=Real.sqrt (C*K*D)
    have hD:0<D:=Real.rpow_pos_of_pos hδ _
    have hZ:0<Z:=Real.sqrt_pos.2 (by positivity)
    have hZ2:Z^2=C*K*D:=Real.sq_sqrt (by positivity)
    have H:=mul_le_mul_of_nonneg_left h (show 0≤K*a by positivity)
    have hA:a^2*M≤C*K*P*D:=by
      apply le_of_mul_le_mul_left _ hP
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
      have H':=mul_le_mul_of_nonneg_left (hLower.trans H) (sq_nonneg a)
      have he:a^2*(K*a*(C*P^2/a^3*D))=a^0*(C*K*P^2*D):=by field_simp [ha.ne'] <;> ring
      rw [he,pow_zero,one_mul] at H'
      nlinarith only [H']
    have hAM: a*Real.sqrt M≤Real.sqrt P*Z:=by
      apply le_of_sq_le_sq
      · rw [mul_pow,mul_pow,Real.sq_sqrt hM.le,Real.sq_sqrt hP.le,hZ2]
        nlinarith only [hA]
      · positivity
    apply (div_le_iff₀ (mul_pos hK hZ)).2
    have hA':=mul_le_mul_of_nonneg_left hAM (show 0≤K*T by positivity)
    have hB:=mul_le_mul_of_nonneg_right hLower (Real.sqrt_nonneg M)
    have hD': P*M*Real.sqrt M≤Real.sqrt P*Z*(K*T):=by nlinarith only [hA',hB]
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 hP)
    have hP':Real.sqrt P*Real.sqrt P=P:=by rw [←sq,Real.sq_sqrt hP.le]
    calc
      _ = (Real.sqrt P*Real.sqrt P)*M*Real.sqrt M := by ring
      _ = P*M*Real.sqrt M := by rw [hP']
      _ ≤ _ := hD'.trans_eq (by ring)

end
end R532
