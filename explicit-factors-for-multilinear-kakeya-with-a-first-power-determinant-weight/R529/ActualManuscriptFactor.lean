module
public import R529.ActualFactorization

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- The original factorization, with one absolute constant independent of dimension
and all directions sharing one exceptional set. Line integrals are ordinary real
integrals and the output has finite values everywhere. -/
theorem actual_manuscript_factor :
    ∃ C:ℝ,0<C ∧ ∀ n:ℕ,0<n→∀F:Coord n→ℝ,
      Integrable F volume→(∀ᵐx ∂(volume:Measure (Coord n)),0≤F x)→(∫x,F x)=1→
      ∃g:Coord n×Space n→ℝ,Measurable g ∧ (∀p,0≤g p) ∧
        (∀x:Coord n,∀v:Space n,‖v‖=1→Integrable (fun t:ℝ=>g (x+t•WithLp.ofLp v,v)) volume ∧
          (∫t:ℝ,g (x+t•WithLp.ofLp v,v))≤1) ∧
        (∀ᵐx ∂(volume:Measure (Coord n)),∀v:Fin n→Space n,(∀i,‖v i‖=1)→
          F x*|(columns (fun i=>WithLp.ofLp (v i))).det|≤(C*n)^n*∏i,g (x,v i)):=by
  let C:=2*StepDensity.stepAbsoluteConstant
  have hC:0<C:=by unfold C StepDensity.stepAbsoluteConstant;positivity
  refine ⟨C,hC,?_⟩
  intro n hn F hF hnon hmass
  let r:Residual n:={
    value:=fun x=>max (F x) 0
    nonneg:=fun x=>le_max_right _ _
    integrable:=by
      apply hF.congr
      filter_upwards [hnon] with x hx
      exact (max_eq_left hx).symm}
  have he:r.value=ᵐ[volume]F:=by
    filter_upwards [hnon] with x hx
    exact max_eq_left hx
  have hr:∫x,r.value x=1:=(integral_congr_ae he).trans hmass
  obtain ⟨G,hG,hfin,hline,hpt⟩:=actual_factorization_nonneg hn r hr
  let g:=fun p=> (G p).toReal
  have hg:Measurable g:=hG.ennreal_toReal
  refine ⟨g,hg,fun p=>ENNReal.toReal_nonneg,?_,?_⟩
  · intro x v hv
    have hm:Measurable (fun t:ℝ=>G (x+t•WithLp.ofLp v,v)):=hG.comp (by fun_prop)
    have hL:=hline x v hv
    refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hL.trans_lt ENNReal.one_lt_top).ne,?_⟩
    change (∫t:ℝ,(G (x+t•WithLp.ofLp v,v)).toReal)≤1
    rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun t=>hfin _)]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hL)
  · filter_upwards [he,hnon,hpt] with x hx hx0 hp
    intro v hv
    have H:=hp v hv
    rw [hx] at H
    have hh:0≤C*n:=mul_nonneg hC.le (Nat.cast_nonneg _)
    change ENNReal.ofReal (F x)*ENNReal.ofReal |(columns (fun i=>WithLp.ofLp (v i))).det|≤
      ENNReal.ofReal (C*n)^n*∏i,G (x,v i) at H
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul hx0,ENNReal.ofReal_mul (pow_nonneg hh _),
      ENNReal.ofReal_pow hh,ENNReal.ofReal_prod_of_nonneg (fun i _=>ENNReal.toReal_nonneg)]
    have hpG:(∏i:Fin n,ENNReal.ofReal (g (x,v i)))=∏i:Fin n,G (x,v i):=by
      apply Finset.prod_congr rfl
      intro i hi
      exact ENNReal.ofReal_toReal (hfin _).ne
    rw [hpG]
    exact H

end
end R529
