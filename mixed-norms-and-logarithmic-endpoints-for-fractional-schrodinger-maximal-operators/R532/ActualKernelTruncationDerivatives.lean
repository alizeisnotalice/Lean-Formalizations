module
public import R532.ActualKernelLemma21

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualTruncation (χ:ℝ→ℝ)(M x:ℝ):ℝ:=χ (x/M)

theorem actualTruncation_smooth (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ)(M:ℝ):
    ContDiff ℝ ∞ (actualTruncation χ M):=hχ.comp (contDiff_id.div_const M)

theorem actualTruncation_deriv (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ)(M:ℝ):
    deriv (actualTruncation χ M)=(fun x=>deriv χ (x/M)/M):=by
  funext x
  have H:=((hχ.differentiable (by simp) (x/M)).hasDerivAt.comp x ((hasDerivAt_id x).div_const M))
  have H':HasDerivAt (actualTruncation χ M) (deriv χ (x/M)*(1/M)) x:=H
  rw [H'.deriv]
  ring

theorem actualTruncation_second (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ)(M x:ℝ):
    deriv (deriv (actualTruncation χ M)) x=deriv (deriv χ) (x/M)/M^2:=by
  rw [actualTruncation_deriv χ hχ M]
  have hd:ContDiff ℝ ∞ (deriv χ):=(contDiff_infty_iff_deriv.mp hχ).2
  have H:=(((hd.differentiable (by simp) (x/M)).hasDerivAt.comp x ((hasDerivAt_id x).div_const M)).div_const M)
  have H':HasDerivAt (fun x=>deriv χ (x/M)/M) (deriv (deriv χ) (x/M)*(1/M)/M) x:=H
  rw [H'.deriv]
  ring

theorem actualTruncation_zero_jet (χ:ℝ→ℝ){M S x:ℝ}(hM:0<M)
    (hχS:∀x:ℝ,S < |x| →χ x=0)(hx:M*S<x):
    actualTruncation χ M x=0 ∧ deriv (actualTruncation χ M) x=0∧
      deriv (deriv (actualTruncation χ M)) x=0:=by
  have H:actualTruncation χ M=ᶠ[𝓝 x] (fun _=>0):=by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    unfold actualTruncation
    exact hχS _ (((lt_div_iff₀ hM).2 (by change M*S<y at hy; linarith)).trans_le (le_abs_self _))
  exact ⟨H.eq_of_nhds,by rw [H.deriv_eq,deriv_const],by rw [H.deriv.deriv_eq];simp⟩

theorem actualTruncation_derivative_bounds (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ)
    {S:ℝ}(hS:0<S)(hχS:∀x:ℝ,S < |x| →χ x=0):
    ∃C:ℝ,0<C∧∀M≥1,∀x:ℝ,
      |actualTruncation χ M x|≤C ∧ |deriv (actualTruncation χ M) x|≤C ∧
      |deriv (deriv (actualTruncation χ M)) x|≤C ∧
      (1≤x→|deriv (actualTruncation χ M) x|≤C/x∧
        |deriv (deriv (actualTruncation χ M)) x|≤C/x^2):=by
  have hD:ContDiff ℝ ∞ (deriv χ):=(contDiff_infty_iff_deriv.mp hχ).2
  have hDD:ContDiff ℝ ∞ (deriv (deriv χ)):=(contDiff_infty_iff_deriv.mp hD).2
  obtain ⟨z₀,hz₀,hM₀⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show -S≤S by linarith)) hχ.continuous.abs.continuousOn
  obtain ⟨z₁,hz₁,hM₁⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show -S≤S by linarith)) hD.continuous.abs.continuousOn
  obtain ⟨z₂,hz₂,hM₂⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show -S≤S by linarith)) hDD.continuous.abs.continuousOn
  let Q:=1+|χ z₀|+|deriv χ z₁|+|deriv (deriv χ) z₂|
  have hQ:0<Q:=by dsimp[Q];positivity
  have HQ(y:ℝ):|χ y|≤Q∧|deriv χ y|≤Q∧|deriv (deriv χ) y|≤Q:=by
    by_cases hy:y∈Icc (-S) S
    · exact ⟨(hM₀ hy).trans (by dsimp[Q];linarith [abs_nonneg (deriv χ z₁),abs_nonneg (deriv (deriv χ) z₂)]),
        (hM₁ hy).trans (by dsimp[Q];linarith [abs_nonneg (χ z₀),abs_nonneg (deriv (deriv χ) z₂)]),
        (hM₂ hy).trans (by dsimp[Q];linarith [abs_nonneg (χ z₀),abs_nonneg (deriv χ z₁)])⟩
    · have hy':S < |y|:=lt_of_not_ge (fun H=>hy (abs_le.mp H))
      have H:χ=ᶠ[𝓝 y] (fun _=>0):=by
        have hO:IsOpen {x:ℝ|S < |x|}:=isOpen_lt continuous_const continuous_abs
        filter_upwards [hO.mem_nhds hy'] with x hx
        exact hχS x hx
      rw [H.eq_of_nhds,H.deriv_eq,H.deriv.deriv_eq]
      simp [hQ.le]
  let C:=Q*(1+S+S^2)
  have hC:0<C:=by dsimp[C];positivity
  have hQC:Q≤C:=by dsimp[C];nlinarith [mul_nonneg hQ.le hS.le,mul_nonneg hQ.le (sq_nonneg S)]
  have hQS:Q*S≤C:=by dsimp[C];nlinarith [mul_nonneg hQ.le (sq_nonneg S)]
  have hQS2:Q*S^2≤C:=by dsimp[C];nlinarith [mul_nonneg hQ.le hS.le]
  refine ⟨C,hC,fun M hM x=>?_⟩
  have hM0:0<M:=zero_lt_one.trans_le hM
  have H:=HQ (x/M)
  rw [actualTruncation_second χ hχ M x,actualTruncation_deriv χ hχ M]
  simp only [abs_div,abs_of_pos hM0,abs_of_pos (sq_pos_of_pos hM0)]
  refine ⟨H.1.trans hQC,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_right H.2.1 hM0.le).trans ((div_le_self hQ.le hM).trans hQC)
  · exact (div_le_div_of_nonneg_right H.2.2 (sq_nonneg M)).trans ((div_le_self hQ.le (one_le_pow₀ hM)).trans hQC)
  · intro hx
    have hx0:0<x:=zero_lt_one.trans_le hx
    by_cases hR:x≤M*S
    · constructor
      · refine (div_le_div_of_nonneg_right H.2.1 hM0.le).trans ?_
        have hR':x/M≤S:=(div_le_iff₀ hM0).2 (by simpa [mul_comm] using hR)
        apply (le_div_iff₀ hx0).2
        calc
          _=Q*(x/M):=by ring
          _≤Q*S:=mul_le_mul_of_nonneg_left hR' hQ.le
          _≤C:=hQS
      · refine (div_le_div_of_nonneg_right H.2.2 (sq_nonneg M)).trans ?_
        have hR':x/M≤S:=(div_le_iff₀ hM0).2 (by simpa [mul_comm] using hR)
        apply (le_div_iff₀ (sq_pos_of_pos hx0)).2
        calc
          _=Q*(x/M)^2:=by ring
          _≤Q*S^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hx0.le hM0.le) hR' 2) hQ.le
          _≤C:=hQS2
    · have hZ:=actualTruncation_zero_jet χ hM0 hχS (lt_of_not_ge hR)
      have hd := hZ.2.1
      rw [actualTruncation_deriv χ hχ M] at hd
      have hdd := hZ.2.2
      rw [actualTruncation_second χ hχ M x] at hdd
      have Hd:deriv χ (x/M)=0:= (div_eq_zero_iff.mp hd).resolve_right hM0.ne'
      have Hdd:deriv (deriv χ) (x/M)=0:= (div_eq_zero_iff.mp hdd).resolve_right (pow_ne_zero _ hM0.ne')
      simp [Hd,Hdd,div_nonneg hC.le hx0.le,div_nonneg hC.le (sq_nonneg x)]

end
end R532
