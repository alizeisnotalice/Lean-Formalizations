module
public import R604.ActualTwoDimensionalPrepared

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- Entire physical two-dimensional multiscale comparison estimate
on a prepared sample family, including actual error, grouped
comparison, expectation, and telescope. Only the separate geometric
construction of the prepared family from a general SA cell remains. -/
theorem actual_twoDimensional_prepared_bound (n s d K:ℕ):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{Ω α β γ:Type*}[MeasurableSpace Ω][DecidableEq β][DecidableEq γ]
      (μ:Measure Ω)[IsProbabilityMeasure μ]{v:α→Fin s→Ambient (n+1)}
      {E:Finset α}{f:AmbientL2 (n+1)}{J:ℕ}
      (P:TwoDimensionalPrepared (β:=β) (γ:=γ) (d:=d) (K:=K) (v:=v) μ E f J)
      (hf:f≠0)(hE:1≤E.card)
      (hSum:(∑j∈Finset.range J,((2:ℝ)^j)^(1/4:ℝ))≤16*(E.card:ℝ)^(1/8:ℝ))
      (hTerm:(E.card:ℝ)/(2:ℝ)^J≤(E.card:ℝ)^(1/2:ℝ)),
      ennL2Size volume (smoothGroupMaxRat E v f)≤
        31*(C*(ENNReal.ofReal P.B)^M*
          (1+P.A₀+192*((P.K₀:ℝ≥0∞)*P.A₁)^(3/4:ℝ)))^(1/2:ℝ)*
          ENNReal.ofReal ((E.card:ℝ)^(1/4:ℝ))*ENNReal.ofReal ‖f‖:=by
  obtain ⟨M₀,C₀,hC₀,H₀⟩:=actual_twoDimensional_initial n s d K
  obtain ⟨M₁,C₁,hC₁,H₁⟩:=actual_conflict_partition_energy n s d K
  obtain ⟨M₂,C₂,hC₂,H₂⟩:=actualComparisonFamily_error_square n s d K
  let M:=M₀+M₁+M₂
  let C:=C₀+C₁+C₂
  refine ⟨M,C,by dsimp [C];finiteness,?_⟩
  intro Ω α β γ _ _ _ μ _ v E f J P hf hE hSum hTerm
  let B:=ENNReal.ofReal P.B
  have hB:1≤B:=by simpa [B] using ENNReal.ofReal_le_ofReal P.hB
  let A:=C*B^M*(1+P.A₀+192*((P.K₀:ℝ≥0∞)*P.A₁)^(3/4:ℝ))
  let I:=fun _ : Ω=>C*B^M*P.A₀*(ENNReal.ofReal (Real.log (2+(E.card:ℝ))))^2*ENNReal.ofReal ‖f‖^2
  let T:=fun ω=>C*B^M*∑z∈E,ENNReal.ofReal ‖(P.F ω J).proj z f‖^2
  let D:=fun j ω=>C*B^M*ENNReal.ofReal ‖f‖^2*∑a∈E.image (P.g ω j),
        P.p ω j (P.c ω j a)*(ENNReal.ofReal (Real.log (2+(comparisonGroup (P.g ω j) E a).card)))^2
  have hCB:C*B^M≠⊤:=by dsimp [B,C];finiteness
  have hMeasT:AEMeasurable T μ:=aemeasurable_const.mul P.termMeas
  have hMeasD:∀j<J,AEMeasurable (D j) μ:=fun j hj=>aemeasurable_const.mul (P.groupMeas j hj)
  have hUp:∀ω j, (P.F ω j).B≤P.B→∀i≤M,ENNReal.ofReal (P.F ω j).B^i≤B^M:=by
    intro ω j h j' hj'
    exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) _).trans (pow_le_pow_right' hB hj')
  have hInit:∀ᵐω∂μ,∫⁻x,((P.F ω 0).maxRat E f x)^2∂volume≤I ω:=by
    filter_upwards [P.Bnd,P.hInit] with ω hω hG
    apply (H₀ (P.F ω 0) E (P.g ω 0) (P.curves ω 0) f).trans
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (by dsimp [C];exact le_self_add.trans le_self_add)
      (hUp ω 0 (hω 0 (Nat.zero_le _)) M₀ (by dsimp [M];omega))) hG) le_rfl) le_rfl
  have hLast:∀ᵐω∂μ,∫⁻x,((P.F ω J).errMaxRat E f x)^2∂volume≤T ω:=by
    filter_upwards [P.Bnd] with ω hω
    apply (H₂ (P.F ω J) E f).trans
    exact mul_le_mul' (mul_le_mul' (by dsimp [C];exact le_add_self)
      (hUp ω J (hω J le_rfl) M₂ (by dsimp [M];omega))) le_rfl
  have hDiff:∀ᵐω∂μ,∀j<J,∫⁻x,(comparisonDifferenceMax (P.F ω j) (P.F ω (j+1)) E f x)^2∂volume≤D j ω:=by
    filter_upwards [P.Bnd,P.oldBad,P.newBad] with ω hω hOld hNew
    intro j hj
    apply (H₁ (P.F ω j) (P.F ω (j+1)) E (P.g ω j) (P.c ω j)
      (P.curves ω j) (P.nextCurves ω j) f hf (P.S ω j) (P.hS ω j) (P.p ω j) (P.hProb ω j)
      (hOld j hj) (hNew j hj)).trans
    have hMax:ENNReal.ofReal (max (P.F ω j).B (P.F ω (j+1)).B)^M₁≤B^M:=
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (max_le (hω j hj.le) (hω (j+1) (by omega)))) _).trans
        (pow_le_pow_right' hB (by dsimp [M];omega))
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (by dsimp [C];exact le_add_self.trans le_self_add) hMax) le_rfl) le_rfl
  have hA₀:C*B^M*P.A₀≤A:=by
    unfold A
    apply mul_le_mul' le_rfl
    exact le_add_self.trans le_self_add
  have hA₂:C*B^M≤A:=by
    unfold A
    exact le_mul_of_one_le_right' (le_self_add.trans le_self_add)
  have hA₁:(C*B^M)*(192*((P.K₀:ℝ≥0∞)*P.A₁)^(3/4:ℝ))≤A:=by
    unfold A
    exact mul_le_mul' le_rfl le_add_self
  have hSqrt:(A^(1/2:ℝ))^2=A:=by
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
  have hEI:(∫⁻ω,I ω∂μ)≤(A^(1/2:ℝ))^2*ENNReal.ofReal (Real.log (2+(E.card:ℝ)))^2*ENNReal.ofReal ‖f‖^2:=by
    rw [hSqrt]
    simp only [I,lintegral_const,measure_univ,mul_one]
    exact mul_le_mul' (mul_le_mul' hA₀ le_rfl) le_rfl
  have hET:(∫⁻ω,T ω∂μ)≤(A^(1/2:ℝ))^2*ENNReal.ofReal ((E.card:ℝ)/(2:ℝ)^J)*ENNReal.ofReal ‖f‖^2:=by
    rw [hSqrt]
    unfold T
    rw [lintegral_const_mul' _ _ hCB]
    exact (mul_le_mul' le_rfl P.hTerm).trans (by rw [←mul_assoc];exact mul_le_mul' (mul_le_mul' hA₂ le_rfl) le_rfl)
  have hED:∀j<J,(∫⁻ω,D j ω∂μ)≤(A^(1/2:ℝ))^2*
      ENNReal.ofReal ((E.card:ℝ)^(1/4:ℝ)*((2:ℝ)^j)^(1/2:ℝ))*ENNReal.ofReal ‖f‖^2:=by
    intro j hj
    rw [hSqrt]
    unfold D
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hCB (by finiteness))]
    apply (mul_le_mul' le_rfl (P.expected_group j hj)).trans
    have hEq:ENNReal.ofReal ((E.card:ℝ)^(1/4:ℝ)*((2:ℝ)^j)^(1/2:ℝ))=
        (E.card:ℝ≥0∞)^(1/4:ℝ)*((2^j:ℕ):ℝ≥0∞)^(1/2:ℝ):=by
      rw [ENNReal.ofReal_mul (by positivity)]
      rw [show (2:ℝ)^j=((2^j:ℕ):ℝ) by push_cast;ring]
      rw [←ENNReal.ofReal_natCast E.card,←ENNReal.ofReal_natCast (2^j),ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num:0≤(1/4:ℝ)),ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num:0≤(1/2:ℝ))]

    rw [hEq]
    calc
      _=(C*B^M*(192*((P.K₀:ℝ≥0∞)*P.A₁)^(3/4:ℝ)))*
        ((E.card:ℝ≥0∞)^(1/4:ℝ)*((2^j:ℕ):ℝ≥0∞)^(1/2:ℝ))*ENNReal.ofReal ‖f‖^2:=by ac_rfl
      _≤_:=mul_le_mul' (mul_le_mul' hA₁ le_rfl) le_rfl
  exact actual_twoDimensional_telescope μ P.F J E f I T D (A^(1/2:ℝ)) hE hSum hTerm
    aemeasurable_const hMeasT hMeasD hInit hLast hDiff hEI hET hED

end
end R604
