module
public import R532.ActualGlidingTruncatedTheorem

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section

/-- The usual strict-superlevel weak-L^p operator constant, on the same
actual truncated angular-frequency inputs. No finite-measure restriction
on the full output superlevel set appears in this definition. -/
def paperTruncatedDistributionConstant (α s a M:ℝ)(p:ℝ≥0∞)(U:Set ℝ):ℝ≥0∞:=
  sSup {r|∃f:GlideSchwartz,f≠0∧paperTruncatedBand M f∧
    ∃ell:ℝ,0<ell∧
      r=ENNReal.ofReal ell*(volume {x|x∈U∧ENNReal.ofReal ell<paperTruncatedMaximal α a f x})^((1/p).toReal)/
        eLpNorm (shortWeightedInput s 0 f) p volume}

/-- Restricted-superlevel test implies the standard distribution lower
bound, with harmless numerical factor two. This works also when the
full output superlevel has infinite measure. -/
theorem paperTruncatedWeak_le_distribution (α s a M:ℝ)(p:ℝ≥0∞)(U:Set ℝ):
    paperTruncatedWeakConstant α s a M p U≤2*paperTruncatedDistributionConstant α s a M p U:=by
  unfold paperTruncatedWeakConstant
  apply sSup_le
  intro r hr
  obtain ⟨f,hf,hBand,E,hE,hEU,hE0,hEf,ell,hell,hA,rfl⟩:=hr
  let S:={x:ℝ|x∈U∧ENNReal.ofReal (ell/2)<paperTruncatedMaximal α a f x}
  have hhalf:0<ell/2:=by positivity
  have hB:ENNReal.ofReal (ell/2)<ENNReal.ofReal ell:=
    (ENNReal.ofReal_lt_ofReal_iff hell).mpr (by linarith)
  have hES:∀ᵐx∂volume,x∈E→x∈S:=by
    filter_upwards [(ae_restrict_iff' hE).mp hA] with x hx hEx
    exact ⟨hEU hEx,hB.trans_le (hx hEx)⟩
  have hMass:volume E≤volume S:=measure_mono_ae hES
  let e:=(1/p).toReal
  let d:=eLpNorm (shortWeightedInput s 0 f) p volume
  have hD:ENNReal.ofReal (ell/2)*(volume S)^e/d≤paperTruncatedDistributionConstant α s a M p U:=
    le_sSup (show _∈{r|∃f:GlideSchwartz,f≠0∧paperTruncatedBand M f∧
      ∃ell:ℝ,0<ell∧r=ENNReal.ofReal ell*(volume {x|x∈U∧ENNReal.ofReal ell<paperTruncatedMaximal α a f x})^((1/p).toReal)/
        eLpNorm (shortWeightedInput s 0 f) p volume} from
      ⟨f,hf,hBand,ell/2,hhalf,rfl⟩)
  change ENNReal.ofReal ell*(volume E)^e/d≤_
  have hScale:ENNReal.ofReal ell=2*ENNReal.ofReal (ell/2):=by
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    congr 1
    ring
  calc
    _≤ENNReal.ofReal ell*(volume S)^e/d:=
      ENNReal.div_le_div (mul_le_mul_right (ENNReal.rpow_le_rpow hMass ENNReal.toReal_nonneg) _) le_rfl
    _=2*(ENNReal.ofReal (ell/2)*(volume S)^e/d):=by rw [hScale];simp only [div_eq_mul_inv];ac_rfl
    _≤_:=mul_le_mul_right hD _

theorem paperTruncated_distribution_rate {α s a:ℝ}{p:ℝ≥0∞}{U:Set ℝ}
    (rate:ℝ→ℝ)(H:∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*rate M)≤paperTruncatedWeakConstant α s a M p U):
    ∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*rate M)≤paperTruncatedDistributionConstant α s a M p U:=by
  obtain ⟨c,hc,Hc⟩:=H
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [Hc] with M hM
  have h:=hM.trans (paperTruncatedWeak_le_distribution α s a M p U)
  have hS:2*ENNReal.ofReal (c/2*rate M)=ENNReal.ofReal (c*rate M):=by
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    congr 1
    ring
  rw [←hS] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num:(2:ℝ≥0∞)≠0) (by norm_num:(2:ℝ≥0∞)≠⊤)).mp h

theorem actual_first_endpoint_truncated_distribution_constant {α a:ℝ}(hα:0<α)(hα1:α<1)(ha:0<a)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*Real.log (Real.log M))≤paperTruncatedDistributionConstant α (α/2) a M 1 U:=
  paperTruncated_distribution_rate (fun M=>Real.log (Real.log M))
    (actual_first_endpoint_truncated_weak_constant hα hα1 ha hU hne)

theorem actual_cubic_endpoint_truncated_distribution_constant {α a:ℝ}(hα:0<α)(hα1:α<1)(ha:0<a)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*Real.sqrt (Real.log (Real.log M)))≤paperTruncatedDistributionConstant α (α/6) a M 3 U:=
  paperTruncated_distribution_rate (fun M=>Real.sqrt (Real.log (Real.log M)))
    (actual_cubic_endpoint_truncated_weak_constant hα hα1 ha hU hne)

end
end R532
