module
public import R545.ActualPerturbPower
public import R543.ActualANCCommonSpread

@[expose] public section
namespace R545.Actual

open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section

/-- Literal quantitative part of R545 Lemma 2.1. The constants are chosen
solely from dimension, enlargement factor and modulus, uniformly for
every actual probability measure on the entire Euclidean space. -/
theorem actual_local_perturbation {d:ℕ}(c:ℝ)(φ:ℝ→ℝ)(hmod:ancModulus φ):
    ∃ ell:NNReal,∃ρ C:ℝ,0<ell ∧ 0<ρ ∧ 0<C ∧
      ∀(μ:Measure (EVec d))[IsProbabilityMeasure μ],∀r₀:ℝ,
      supportedEuclideanANC μ c r₀ φ →
      ∀ (e:EVec d),‖e‖=1 → ∀(b:ℝ)(E:EVec d→ℝ),LipschitzWith ell E →
      ∀(z:EVec d)(r t:ℝ),0<r → r≤r₀ → 0<t → t<1 →
      μ (perturbTube (affinePerturbed e b E) z r (t*r))≤
        ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)):=by
  obtain ⟨K,hK⟩:=exists_nat_gt (max c 1)
  have hc:c≤(K:ℝ):=(le_max_left _ _).trans hK.le
  have h1:1≤K:=by exact_mod_cast (le_max_right c 1).trans hK.le
  let N:ℕ:=(4*K+1)^d
  have hN:0<(N:ℝ):=by dsimp[N];positivity
  obtain ⟨u,hu,hφ⟩:=hmod (1/(2*(N:ℝ))) (by positivity)
  let τ:=min (1/8:ℝ) (u/8)
  have hτ:0<τ:=lt_min (by norm_num) (by positivity)
  have hτ4:τ<1/4:=(min_le_left _ _).trans_lt (by norm_num)
  have hτu:4*τ<u:=by linarith [min_le_right (1/8:ℝ) (u/8)]
  have hsmall:ENNReal.ofReal (φ (4*τ))*((4*K+1)^d:ℕ)≤(1/2:ℝ≥0∞):=by
    change ENNReal.ofReal (φ (4*τ))*(N:ℝ≥0∞)≤_
    have hh:=ENNReal.ofReal_le_ofReal (hφ _ (by positivity) hτu)
    calc
      _ ≤ ENNReal.ofReal (1/(2*(N:ℝ)))*(N:ℝ≥0∞):=mul_le_mul_left hh _
      _ = ENNReal.ofReal ((1/(2*(N:ℝ)))*(N:ℝ)):=by
        rw [ENNReal.ofReal_mul (by positivity : 0≤1/(2*(N:ℝ))),ENNReal.ofReal_natCast]
      _ = _:=by rw [show (1/(2*(N:ℝ)))*(N:ℝ)=1/2 by field_simp,ENNReal.ofReal_div_of_pos (by norm_num)];norm_num
  let ell:NNReal:=⟨τ,hτ.le⟩
  let Q:ℝ:=(3*(K:ℝ)+2)/τ
  have hQ:1<Q:=by
    dsimp[Q]
    apply (lt_div_iff₀ hτ).mpr
    have hk:1≤(K:ℝ):=by exact_mod_cast h1
    linarith
  let ρ:=Real.log 2/Real.log Q
  let C:=((4*(K:ℝ))/τ)^ρ
  have hρ:0<ρ:=div_pos (Real.log_pos (by norm_num)) (Real.log_pos hQ)
  refine ⟨ell,ρ,C,by exact_mod_cast hτ,hρ,by dsimp[C];positivity,?_⟩
  intro μ _ r₀ hμ e he b E hE z r t hr hr₀ ht ht1
  have hstep:∀z:EVec d,∀s w:ℝ,0<w→w≤r₀→
      μ (perturbTube (affinePerturbed e b E) z s (τ*w))≤
      (1/2:ℝ≥0∞)*μ (perturbTube (affinePerturbed e b E) z (s+K*w) ((3*(K:ℝ)+2)*w)):=
    fun z s w hw hwr=>perturbTube_one_step μ c r₀ φ hμ K h1 hc hτ hτ4 hsmall e he b (le_refl _) hE z s hw hwr
  exact perturb_power_receiver μ _ (by exact_mod_cast h1) hτ hτ4 hstep z hr hr₀ ht ht1

end
end R545.Actual
