module
public import R604.ActualSamplingNormExpectation
public import R604.ActualGeneralCurveGroupBound
public import R604.ActualTwoDimensionalTelescope

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- A verified all-L² positive maximal square bound implies the actual
strong operator norm, for arbitrary measurable finite-norm inputs and
every independent positive real radius. -/
theorem actual_group_strong_norm_receiver {n s:ℕ}{α:Type*}(E:Finset α)
    (V:α→Fin s→Ambient (n+1))(A:ℝ≥0∞)
    (hBound:∀f:AmbientL2 (n+1),
      (∫⁻x,(groupMaximal E V f x)^2∂volume)≤A^2*ENNReal.ofReal ‖f‖^2):
    strongOperatorNorm 2 (groupMaximal E V)≤A:=by
  unfold strongOperatorNorm
  apply iSup_le
  intro g
  apply iSup_le
  intro hg
  apply iSup_le
  intro hn
  let f:AmbientL2 (n+1):=hg.toLp g
  have hG:f=ᵐ[volume]g:=MemLp.coeFn_toLp hg
  have hEq:groupMaximal E V f=ᵐ[volume]groupMaximal E V g:=groupMaximal_ae_eq E V hG
  have hN:eLpNorm g 2 volume=ENNReal.ofReal ‖f‖:=by
    rw [←eLpNorm_congr_ae hG,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  have hL:=hBound f
  have hM:AEMeasurable (groupMaximal E V g) volume:=(groupMaximalL2_aemeasurable E V f).congr hEq
  have hInt:(∫⁻x,(groupMaximal E V f x)^2∂volume)=∫⁻x,(groupMaximal E V g x)^2∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [hEq] with x hx
    rw [hx]
  have hR:eLpNorm (groupMaximal E V g) 2 volume≤A*ENNReal.ofReal ‖f‖:=by
    rw [eLpNorm_ENN_two_power hM]
    have H:=ENNReal.rpow_le_rpow (hInt ▸ hL) (by norm_num:0≤(1/2:ℝ))
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),ennreal_half_square] using H
  rw [hN]
  apply (ENNReal.div_le_iff_le_mul (Or.inl (by rw [←hN];exact hn)) (Or.inl ENNReal.ofReal_ne_top)).mpr
  exact hR

/-- The all-real positive maximal estimate on a one-parameter honest
semialgebraic group carrier, expressed as the actual strong norm. -/
theorem actual_one_parameter_group_strong_norm (n s:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{D:ℕ}{S:Set (Ambient 1)}{V:Ambient 1→Fin s→Ambient (n+1)}
      (H:GroupCarrier D 1 S V)(E:Finset (Ambient 1))(hE:∀z∈E,z∈S),
      strongOperatorNorm 2 (groupMaximal E V)≤
        C*(((curveGroupCoverBudgetPoly (n+1) s).eval D:ℕ):ℝ≥0∞)*
          ENNReal.ofReal (Real.log (2+E.card)):=by
  obtain ⟨C,hC,HC⟩:=actual_one_parameter_group_log_bound n s
  refine ⟨C+1,by finiteness,?_⟩
  intro D S V H E hE
  let B:ℝ≥0∞:=((curveGroupCoverBudgetPoly (n+1) s).eval D:ℕ)
  have hB: B≤B^2:=by
    rcases le_total B 1 with h|h
    · have hD:((curveGroupCoverBudgetPoly (n+1) s).eval D)=0∨((curveGroupCoverBudgetPoly (n+1) s).eval D)=1:=by
        have H:((curveGroupCoverBudgetPoly (n+1) s).eval D)≤1:=by unfold B at h;exact_mod_cast h
        omega
      rcases hD with hD|hD <;> simp [B,hD]
    · simpa [pow_two] using le_mul_of_one_le_right' h (a:=B)
  have hC':C≤(C+1)^2:=by
    have H:1≤C+1:=by simp
    exact (le_add_right (le_refl C)).trans (by simpa [pow_two] using le_mul_of_one_le_right' H (a:=C+1))
  apply actual_group_strong_norm_receiver
  intro f
  apply (HC H E id (fun z hz=>hE z hz) f).trans
  rw [mul_pow,mul_pow]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' hC' hB) le_rfl) le_rfl

end
end R604
