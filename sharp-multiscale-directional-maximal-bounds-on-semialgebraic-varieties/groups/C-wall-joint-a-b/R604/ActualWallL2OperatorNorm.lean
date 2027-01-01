module
public import R604.ActualWallCanonicalSmooth
public import R604.ActualGroupStrongNormReceiver

@[expose] public section
namespace R604
open Set Filter MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- The full L² operator norm over all Hilbert-space elements; the
zero input is not used as a ratio. -/
def wallL2OperatorNorm {n:ℕ}(M:AmbientL2 n→Ambient n→ℝ≥0∞):ℝ≥0∞:=
  ⨆f:AmbientL2 n,⨆(_:f≠0),ennL2Size volume (M f)/ENNReal.ofReal ‖f‖

theorem wallL2OperatorNorm_apply {n:ℕ}(M:AmbientL2 n→Ambient n→ℝ≥0∞)
    (hM:ennL2Size volume (M 0)=0)(f:AmbientL2 n):
    ennL2Size volume (M f)≤wallL2OperatorNorm M*ENNReal.ofReal ‖f‖:=by
  by_cases hf:f=0
  · subst f;simp [hM]
  have hF:ENNReal.ofReal ‖f‖≠0:=by simpa using hf
  have h:ennL2Size volume (M f)/ENNReal.ofReal ‖f‖≤wallL2OperatorNorm M:=by
    unfold wallL2OperatorNorm
    exact le_iSup_of_le f (le_iSup_of_le hf le_rfl)
  exact (ENNReal.div_le_iff_le_mul (Or.inl hF) (Or.inl ENNReal.ofReal_ne_top)).mp h

theorem actualAllowedSmoothMax_zero {n s:ℕ}{α:Type*}(E:Finset α)
    (v:α→Fin s→Ambient (n+1))(U:α→Set (Fin s→ℝ)):
    ennL2Size volume (actualAllowedSmoothMax E v U 0)=0:=by
  have H:=actualAllowedSmoothMax_unique E v U 0 (fun _ _ _=>0)
    (by intro z hz r
        rw [←actualBoundedMultiplierCLM_apply,map_zero]
        exact Lp.coeFn_zero _ _ _) (by filter_upwards [] with x z hz;exact continuous_const)
  rw [←ennL2Size_congr_ae H]
  simp [allowedRadiusMax,ennL2Size]

theorem groupMaximalL2_zero {n s:ℕ}{α:Type*}(E:Finset α)(w:α→Fin s→Ambient (n+1)):
    ennL2Size volume (groupMaximal E w (0:AmbientL2 (n+1)))=0:=by
  have H:=groupMaximal_ae_eq E w (Lp.coeFn_zero ℂ 2 volume)
  rw [ennL2Size_congr_ae H]
  simp [groupMaximal,groupAverage,ennL2Size]

/-- For true positive group maxima, the quotient-space norm agrees
with the original full function-space norm. This rules out a
restriction to smooth or finite-support inputs. -/
theorem wallL2OperatorNorm_group_eq {n s:ℕ}{α:Type*}(E:Finset α)(w:α→Fin s→Ambient (n+1)):
    wallL2OperatorNorm (fun f:AmbientL2 (n+1)=>groupMaximal E w f)=strongOperatorNorm 2 (groupMaximal E w):=by
  apply le_antisymm
  · unfold wallL2OperatorNorm
    refine iSup₂_le fun f hf=>?_
    have hN:eLpNorm (f:Ambient (n+1)→ℂ) 2 volume=ENNReal.ofReal ‖f‖:=by
      rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
    have h0:eLpNorm (f:Ambient (n+1)→ℂ) 2 volume≠0:=by rw [hN];simpa using hf
    have hM:=groupMaximalL2_aemeasurable E w f
    have hL:eLpNorm (groupMaximal E w f) 2 volume=ennL2Size volume (groupMaximal E w f):=eLpNorm_ENN_two_power hM
    rw [←hL,←hN]
    exact le_iSup_of_le (f:Ambient (n+1)→ℂ) (le_iSup_of_le (Lp.memLp f) (le_iSup_of_le h0 le_rfl))
  · unfold strongOperatorNorm
    refine iSup_le fun g=>iSup_le fun hg=>iSup_le fun h0=>?_
    let f:AmbientL2 (n+1):=hg.toLp g
    have hG:f=ᵐ[volume]g:=MemLp.coeFn_toLp hg
    have hN:eLpNorm g 2 volume=ENNReal.ofReal ‖f‖:=by
      rw [←eLpNorm_congr_ae hG,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
    have hf:f≠0:=by intro H;rw [H] at hN;exact h0 (by simpa using hN)
    have hEq:=groupMaximal_ae_eq E w hG
    have hM:=groupMaximalL2_aemeasurable E w f
    rw [←eLpNorm_congr_ae hEq,eLpNorm_ENN_two_power hM,hN]
    exact le_iSup_of_le f (le_iSup_of_le hf le_rfl)

end
end R604
