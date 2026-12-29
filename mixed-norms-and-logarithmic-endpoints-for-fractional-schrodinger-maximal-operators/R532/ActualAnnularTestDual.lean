module
public import R532.ActualAnnularPhysicalTestBounds

@[expose] public section
namespace R532
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace Interval
noncomputable section

def annularTestPhase (z:ℂ):ℂ:=z/(‖z‖:ℂ)

theorem annularTestPhase_measurable:Measurable annularTestPhase:=by
  unfold annularTestPhase
  fun_prop

theorem annularTestPhase_norm (z:ℂ):‖annularTestPhase z‖≤1:=by
  unfold annularTestPhase
  by_cases h:z=0
  · simp[h]
  · rw[norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

theorem annularTestPhase_pair (z:ℂ):conj (annularTestPhase z)*z=(‖z‖:ℂ):=by
  unfold annularTestPhase
  by_cases h:z=0
  · subst z;simp
  · rw[map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,mul_comm (conj z) z,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    have hz:(‖z‖:ℂ)≠0:=by exact_mod_cast (norm_ne_zero_iff.mpr h)
    field_simp [hz]

namespace AnnularPhase
variable {a b:ℝ} {E:Set ℝ}

theorem localTestSet_L1 (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (U:Set ℝ)(hU:MeasurableSet U)(hVol:volume U≠⊤)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
    (g:AnnularL2 (volume.restrict (Ioc a b)))(T:ℝ)
    (hTest:∀w∈P.localTestSet G χ U,|inner ℝ w g|≤T)
    (lo hi:ℝ→ℝ)(hlo:Measurable lo)(hhi:Measurable hi)(hBounds:∀u,a≤lo u∧hi u≤b):
    ∫u in U,‖annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ lo hi) g u‖≤T:=by
  let μ:=volume.restrict U
  let ν:=volume.restrict (Ioc a b)
  let k:=P.intervalTest G χ lo hi
  let F:=annularFiniteForward ν k g
  let h:=fun u=>annularTestPhase (F u)
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hVol.lt_top⟩
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  have hk:=P.intervalTest_measurable G χ lo hi hχ hφ hlo hhi
  have hg:Measurable (g:ℝ→ℂ):=(Lp.stronglyMeasurable g).measurable
  have hFM:Measurable F:=annularForward_measurable ν k g hk hg
  have hh:Measurable h:=annularTestPhase_measurable.comp hFM
  have hH:∀u,‖h u‖≤1:=fun u=>annularTestPhase_norm (F u)
  have hKB:=P.intervalTest_bound G χ lo hi B hB hχB
  have hp:=annularAdjoint_memLp μ ν k h hk hh B hB hKB hH
  let w:=hp.toLp (actualFiniteAdjoint μ k h)
  have hw:w∈P.localTestSet G χ U:=⟨lo,hi,h,hlo,hhi,hh,hBounds,hH,hp,rfl⟩
  have H:=hTest w hw
  have Hpair:=annularAdjointLp_pair μ ν k h (g:ℝ→ℂ) hk hh hg (Lp.memLp g) B hB hKB hH
  have hEq:(Lp.memLp g).toLp (g:ℝ→ℂ)=g:=by exact Lp.toLp_coeFn g (Lp.memLp g)
  rw[hEq] at Hpair
  have hReal:Complex.re (∫u,conj (h u)*F u∂μ)=∫u,‖F u‖∂μ:=by
    simp_rw[show ∀u,conj (h u)*F u=(‖F u‖:ℂ) from fun u=>annularTestPhase_pair (F u)]
    have H:∫u,((‖F u‖:ℝ):ℂ)∂μ=((∫u,‖F u‖∂μ:ℝ):ℂ):=integral_ofReal
    rw[H,Complex.ofReal_re]
  change inner ℝ w g=Complex.re (∫u,conj (h u)*F u∂μ) at Hpair
  rw[Hpair,hReal] at H
  exact (le_abs_self _).trans H

end AnnularPhase
end
end R532
