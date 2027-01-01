module
public import R604.ActualHigherDimensionalScale

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem higherDimensional_scale_ennreal {N k:ℕ}(hN:1≤N)(hk:3≤k):
    ∃r:ℕ,0<r∧
    ((r+1:ℕ):ℝ≥0∞)^(1-((k:ℝ)-2)/((k:ℝ)-1))*(N:ℝ≥0∞)^(((k:ℝ)-2)/((k:ℝ)-1))≤
      3*(N:ℝ≥0∞)^(((k:ℝ)-1)/(k:ℝ))∧
    (N:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹≤(N:ℝ≥0∞)^(((k:ℝ)-1)/(k:ℝ)):=by
  obtain ⟨r,hr,h₁,h₂⟩:=higherDimensional_scale_choice hN hk
  have hu:=higherDimensional_exponent_positive hk
  have hK:(3:ℝ)≤k:=by exact_mod_cast hk
  have hU:0≤((k:ℝ)-1)/(k:ℝ):=div_nonneg (by linarith) (by linarith)
  refine ⟨r,hr,?_,?_⟩
  · have H:=ENNReal.ofReal_le_ofReal h₁
    rw [ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith [hu.2]),
      ←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hu.1.le,
      ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hU] at H
    simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat] using H
  · have H:=ENNReal.ofReal_le_ofReal h₂
    rw [ENNReal.ofReal_div_of_pos (by positivity),←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hU] at H
    simpa only [div_eq_mul_inv,ENNReal.ofReal_natCast] using H

/-- The exact k-dimensional power bound from genuine comparison
partition geometry at the single chosen scale, the actual
single-label error projection, and a (k-1)-dimensional estimate. -/
theorem actual_higherDimensional_descent (n s d K:ℕ):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α β:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}
      (E:Finset α)(f:AmbientL2 (n+1))(k:ℕ)(hk:3≤k)(hE:1≤E.card)
      (B:ℝ)(hB:1≤B)(A L:ℝ≥0∞)
      (hGeom:∀r:ℕ,0<r→∃(F:ActualComparisonFamily (n+1) s d K α v)(g:α→β),
       F.B≤B∧((E.image g).card:ℝ≥0∞)≤A*((r+1:ℕ):ℝ≥0∞)∧
       (∀a∈E.image g,(∫⁻x,(groupMaximal (comparisonGroup g E a) F.w f x)^2∂volume)≤
          L*((comparisonGroup g E a).card:ℝ≥0∞)^(((k:ℝ)-2)/((k:ℝ)-1))*ENNReal.ofReal ‖f‖^2)∧
       (∑z∈E,ENNReal.ofReal ‖F.proj z f‖^2)≤2*(E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹*ENNReal.ofReal ‖f‖^2),
      (∫⁻x,(smoothGroupMaxRat E v f x)^2∂volume)≤C*(ENNReal.ofReal B)^M*
      (3*L*A^(1-((k:ℝ)-2)/((k:ℝ)-1))+2)*(E.card:ℝ≥0∞)^(((k:ℝ)-1)/(k:ℝ))*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,C,hC,H⟩:=actualSampling_power_descent n s d K
  refine ⟨M,C,hC,?_⟩
  intro α β _ v E f k hk hE B hB A L hGeom
  obtain ⟨r,hr,hScale,hTerm⟩:=higherDimensional_scale_ennreal hE hk
  obtain ⟨F,g,hFB,hCard,hLoc,hErr⟩:=hGeom r hr
  have hu:=higherDimensional_exponent_positive hk
  apply (H F E g f hu.1 hu.2 A L r hCard hLoc hErr).trans
  have hP:ENNReal.ofReal F.B^M≤ENNReal.ofReal B^M:=pow_le_pow_left' (ENNReal.ofReal_le_ofReal hFB) _
  let u:ℝ:=((k:ℝ)-2)/((k:ℝ)-1)
  let z:ℝ≥0∞:=(E.card:ℝ≥0∞)^(((k:ℝ)-1)/(k:ℝ))
  have Hstep:L*A^(1-u)*((r+1:ℕ):ℝ≥0∞)^(1-u)*(E.card:ℝ≥0∞)^u+
      2*(E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹≤L*A^(1-u)*(3*z)+2*z:=by
    rw [mul_assoc (L*A^(1-u)),mul_assoc 2]
    exact add_le_add (mul_le_mul' le_rfl hScale) (mul_le_mul' le_rfl hTerm)
  apply (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hP) Hstep) le_rfl).trans_eq
  unfold u z
  simp only [add_mul,mul_add]
  ac_rfl

end
end R604
