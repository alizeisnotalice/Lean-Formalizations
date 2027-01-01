module
public import R604.ActualInterpolationDistribution
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_eLpNorm_ENNReal_rpow {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {f:X→ℝ≥0∞}(hf:AEMeasurable f μ){p:ℝ}(hp:0<p):
    eLpNorm f (ENNReal.ofReal p) μ=(∫⁻x,(f x)^p∂μ)^(1/p:ℝ):=by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  rfl

theorem actual_interp_bound_root {A B p:ℝ}(hA:0<A)(hB:0<B)(hp:1<p)(hp2:p<2):
    (ENNReal.ofReal (actualInterpPowerConstant p*A^(2-p)*B^(2*p-2)))^(1/p:ℝ)=
      ENNReal.ofReal ((actualInterpPowerConstant p)^(1/p:ℝ))*
        (ENNReal.ofReal A)^(2/p-1:ℝ)*(ENNReal.ofReal B)^(2-2/p:ℝ):=by
  have hC:0≤actualInterpPowerConstant p:=by unfold actualInterpPowerConstant;positivity
  have hp0:0<p:=by linarith
  have hX:0≤2/p-1:=sub_nonneg.mpr ((le_div_iff₀ hp0).mpr (by linarith))
  have hY:0≤2-2/p:=sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hPos:0≤actualInterpPowerConstant p*A^(2-p)*B^(2*p-2):=by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hPos (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hA.le hX,ENNReal.ofReal_rpow_of_nonneg hB.le hY,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
    ←ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hA.le _))]
  apply congrArg ENNReal.ofReal
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hB.le _),
    Real.mul_rpow hC (Real.rpow_nonneg hA.le _),
    ←Real.rpow_mul hA.le,←Real.rpow_mul hB.le]
  congr 1
  · congr 1;field_simp
  · congr 1;field_simp

theorem actual_interp_memLp_input_finite {n:ℕ}{f:Ambient n→ℂ}{p:ℝ}(hp:0<p)
    (hf:MemLp f (ENNReal.ofReal p) volume):
    (∫⁻x,ENNReal.ofReal (‖f x‖^p))≠⊤:=by
  have h:=hf.eLpNorm_ne_top
  rw [eLpNorm_ofReal_power hf.aestronglyMeasurable hp] at h
  intro he;rw [he,ENNReal.top_rpow_of_pos (by positivity)] at h;exact h rfl

/-- Full Marcinkiewicz strong Lp receiver, with literal operator norm
and all representatives, no weakening to bounded/smooth inputs. -/
theorem actual_interp_strong_operator {n:ℕ}(M:MaxOperator n)(A B p:ℝ)
    (hA:0<A)(hB:0<B)(hp:1<p)(hp2:p<2)
    (hWeak:∀g:Ambient n→ℂ,Measurable g→(∫⁻x,ENNReal.ofReal ‖g x‖)≠⊤→
      ∀t>0,ENNReal.ofReal t*volume {x|ENNReal.ofReal t<M g x}≤ENNReal.ofReal A*(∫⁻x,ENNReal.ofReal ‖g x‖))
    (hStrong:∀g:Ambient n→ℂ,Measurable g→(∫⁻x,ENNReal.ofReal (‖g x‖^2))≠⊤→
      AEMeasurable (M g) volume∧(∫⁻x,(M g x)^2)≤(ENNReal.ofReal B)^2*(∫⁻x,ENNReal.ofReal (‖g x‖^2)))
    (hSub:∀g h:Ambient n→ℂ,Measurable g→Measurable h→
      (∫⁻x,ENNReal.ofReal ‖g x‖)≠⊤→(∫⁻x,ENNReal.ofReal (‖h x‖^2))≠⊤→
        AEMeasurable (M (g+h)) volume∧(M (g+h)≤ᵐ[volume]fun x=>M g x+M h x))
    (hCongr:∀{f g:Ambient n→ℂ},f=ᵐ[volume]g→M f=ᵐ[volume]M g):
    strongOperatorNorm (ENNReal.ofReal p) M≤
      ENNReal.ofReal ((actualInterpPowerConstant p)^(1/p:ℝ))*
        (ENNReal.ofReal A)^(2/p-1:ℝ)*(ENNReal.ofReal B)^(2-2/p:ℝ):=by
  unfold strongOperatorNorm
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun h0=>?_
  let g:=hf.aestronglyMeasurable.mk f
  have hg:Measurable g:=hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq:f=ᵐ[volume]g:=hf.aestronglyMeasurable.ae_eq_mk
  have hLg:MemLp g (ENNReal.ofReal p) volume:=hf.ae_eq heq
  have hGfin:=actual_interp_memLp_input_finite (by linarith:0<p) hLg
  have hIn:eLpNorm f (ENNReal.ofReal p) volume=eLpNorm g (ENNReal.ofReal p) volume:=eLpNorm_congr_ae heq
  have hOut:eLpNorm (M f) (ENNReal.ofReal p) volume=eLpNorm (M g) (ENNReal.ofReal p) volume:=eLpNorm_congr_ae (hCongr heq)
  rw [hIn,hOut]
  obtain ⟨hMeas,hP⟩:=actual_interp_operator_power M A B p hA hB hp hp2 hWeak hStrong hSub g hg hGfin
  have hPow:=ENNReal.rpow_le_rpow hP (by positivity:0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),actual_interp_bound_root hA hB hp hp2,
    ←actual_eLpNorm_ENNReal_rpow hMeas (by linarith:0<p),←eLpNorm_ofReal_power hg.aestronglyMeasurable (by linarith:0<p)] at hPow
  exact (ENNReal.div_le_iff (hIn ▸ h0) hLg.eLpNorm_ne_top).mpr hPow
end
end R604
