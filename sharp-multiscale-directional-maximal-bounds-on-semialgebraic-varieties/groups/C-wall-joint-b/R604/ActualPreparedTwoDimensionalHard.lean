module
public import R604.ActualPreparedTwoDimensionalTelescope
public import R604.ActualSortedPhysicalColumns
public import R604.ActualGroupStrongNormReceiver

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- No spectral proxy remains: the prepared cell has the genuine
positive independent-real-radius maximal estimate. The true sorted
base columns and the canonical marker source are constructed from
the original prepared labels. -/
theorem actual_prepared_twoDimensional_hard (n s:ℕ):
    ∃Mi Mt Md:ℕ,∃Ci Ct Cd C:ℝ≥0∞,Ci≠⊤∧Ct≠⊤∧Cd≠⊤∧C≠⊤∧
      ∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) s E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal Finset.univ P.original f x)^2∂volume)≤
        C*(prepared2InitialCost P Q Mi Ci+prepared2TerminalCost P Q Mt Ct+
             prepared2DifferenceCost P Q Md Cd)*
          (ENNReal.ofReal ((Fintype.card α:ℝ)^(1/4:ℝ)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨Mi,Mt,Md,Ci,Ct,Cd,hCi,hCt,hCd,H⟩:=actual_prepared_twoDimensional_telescope n s
  obtain ⟨b,B,hb,hB,HB⟩:=actual_smooth_reduction n s
  let c:=ENNReal.ofReal b
  have hc:c≠0:=(ENNReal.ofReal_pos.mpr hb).ne'
  have hc':c≠⊤:=ENNReal.ofReal_ne_top
  refine ⟨Mi,Mt,Md,Ci,Ct,Cd,c⁻¹^2*31^2,hCi,hCt,hCd,by have :=ENNReal.inv_ne_top.mpr hc;finiteness,?_⟩
  intro E α _ P Q hQ hN f
  by_cases hf:f=0
  · subst f
    have H0:=groupMaximalL2_integral_square (Finset.univ:Finset α) P.original (0:AmbientL2 (n+1))
    simpa using H0
  have hNe:ambientAbsLp f≠0:=by
    intro h
    have H:=ambientAbsLp_norm f
    rw [h,norm_zero] at H
    exact hf (norm_eq_zero.mp H.symm)
  have hNon:(Finset.univ:Finset α).Nonempty:=Finset.one_le_card.mp (by simpa using hN)
  obtain ⟨L,col,idx,_,_,hy,hIdx⟩:=actual_sorted_physical_columns P Finset.univ hNon
  let src:=preparedCanonicalMarkerSource P Q hQ
  have H' := H P Q src col idx (fun z=>hIdx z (Finset.mem_univ _)) hy hN (ambientAbsLp f) hNe
  let A:=prepared2InitialCost P Q Mi Ci+prepared2TerminalCost P Q Mt Ct+prepared2DifferenceCost P Q Md Cd
  have hSq:(∫⁻x,(smoothGroupMaxRat Finset.univ P.original (ambientAbsLp f) x)^2∂volume)≤
      31^2*A*(ENNReal.ofReal ((Fintype.card α:ℝ)^(1/4:ℝ)))^2*ENNReal.ofReal ‖f‖^2:=by
    have Hsq:=pow_le_pow_left' H' 2
    unfold ennL2Size at Hsq
    rw [ennreal_rpow_half_two] at Hsq
    simpa only [mul_pow,ennreal_rpow_half_two,ambientAbsLp_norm,A] using Hsq
  have hAE:∀ᵐx:Ambient (n+1)∂volume,
      groupMaximal Finset.univ P.original f x≤
        c⁻¹*smoothGroupMaxRat Finset.univ P.original (ambientAbsLp f) x:=by
    filter_upwards [HB Finset.univ P.original f] with x hx
    have he:=mul_le_mul' (a:=c⁻¹) le_rfl hx.1
    rw [←mul_assoc,ENNReal.inv_mul_cancel hc hc',one_mul] at he
    exact he
  apply (lintegral_mono_ae (hAE.mono (fun _ h=>pow_le_pow_left' h 2))).trans
  simp only [mul_pow]
  rw [lintegral_const_mul _ ((smoothGroupMaxRat_measurable _ _ _).pow_const 2)]
  exact (mul_le_mul' le_rfl hSq).trans_eq (by dsimp [A];ring)

end
end R604
