module
public import R587.ActualFreeVarianceIteration
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory
open scoped CStarAlgebra ComplexOrder

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeMoment_one (τ:RealTracialState A){D:A}(hD:0≤D):
    freeMoment τ D 1=τ D:=by
  unfold freeMoment
  simp only [Real.rpow_one]
  rw [cfc_id' ℝ D hD.isSelfAdjoint]

theorem freeMoment_two (τ:RealTracialState A){D:A}(hD:0≤D):
    freeMoment τ D 2=τ (D^2):=by
  unfold freeMoment
  have he:(fun x:ℝ=>x^(2:ℝ))=(fun x:ℝ=>x^(2:ℕ)):=by ext x;exact Real.rpow_natCast x 2
  rw [he]
  have H:=cfc_pow (fun x:ℝ=>x) 2 D
  rw [cfc_id' ℝ D hD.isSelfAdjoint] at H
  exact congrArg (fun a:A=>τ a) H

/-- Actual logarithmic convexity of spectral moments on a compact positive
spectrum, by normalized scalar weighted AM-GM and integration. -/
theorem freeMoment_logconvex (τ:RealTracialState A){D:A}(hD:0≤D)(hm:τ D=1)
    {a b t:ℝ}(ha:0<a)(hb:0<b)(ht:t∈Icc 0 1):
    freeMoment τ D ((1-t)*a+t*b)≤(freeMoment τ D a)^(1-t)*(freeMoment τ D b)^t:=by
  rcases eq_or_lt_of_le ht.1 with hz|ht₀
  · subst t;simp
  rcases eq_or_lt_of_le ht.2 with h1|ht₁
  · subst t;simp
  let μ:=tracialSpectralMeasure τ D hD.isSelfAdjoint
  let U:=freeMoment τ D a
  let V:=freeMoment τ D b
  let W:=U^(1-t)*V^t
  have hU:0<U:=freeMoment_pos τ hD hm ha
  have hV:0<V:=freeMoment_pos τ hD hm hb
  have hW:0<W:=mul_pos (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hV _)
  have hc:0<(1-t)*a+t*b:=add_pos (mul_pos (by linarith) ha) (mul_pos ht₀ hb)
  have hi:∀r:ℝ,0≤r→Integrable (fun x:spectrum ℝ D=>(x:ℝ)^r) μ:=by
    intro r hr
    exact ((Real.continuous_rpow_const hr).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp:∀x:spectrum ℝ D,(x:ℝ)^((1-t)*a+t*b)/W ≤
      (1-t)*((x:ℝ)^a/U)+t*((x:ℝ)^b/V):=by
    intro x
    have hx:=spectrum_nonneg_of_nonneg hD x.property
    have H:=Real.geom_mean_le_arith_mean2_weighted (show 0≤1-t by linarith) ht₀.le
      (div_nonneg (Real.rpow_nonneg hx a) hU.le)
      (div_nonneg (Real.rpow_nonneg hx b) hV.le) (show (1-t)+t=1 by ring)
    have he:((x:ℝ)^a/U)^(1-t)*((x:ℝ)^b/V)^t=(x:ℝ)^((1-t)*a+t*b)/W:=by
      rcases eq_or_lt_of_le hx with hz|hxp
      · rw [←hz,Real.zero_rpow ha.ne',Real.zero_rpow hb.ne',Real.zero_rpow hc.ne',zero_div,zero_div,
          zero_div,Real.zero_rpow (by linarith:1-t≠0),Real.zero_rpow ht₀.ne',zero_mul]
      · rw [Real.div_rpow (Real.rpow_nonneg hx _) hU.le,Real.div_rpow (Real.rpow_nonneg hx _) hV.le,
          ←Real.rpow_mul hx,←Real.rpow_mul hx,div_mul_div_comm,←Real.rpow_add hxp]
        unfold W
        congr 2 <;> ring
    rwa [he] at H
  have hI:=integral_mono ( (hi _ hc.le).div_const W )
    (((hi _ ha.le).div_const U).const_mul (1-t) |>.add (((hi _ hb.le).div_const V).const_mul t)) hp
  change (∫ x:spectrum ℝ D,(x:ℝ)^((1-t)*a+t*b)/W ∂μ) ≤
    ∫ x:spectrum ℝ D,(1-t)*((x:ℝ)^a/U)+t*((x:ℝ)^b/V) ∂μ at hI
  rw [integral_div,integral_add (((hi _ ha.le).div_const U).const_mul _)
    (((hi _ hb.le).div_const V).const_mul _),integral_const_mul,integral_const_mul,integral_div,integral_div] at hI
  change (∫ x:spectrum ℝ D,(x:ℝ)^((1-t)*a+t*b) ∂μ)/W ≤
    (1-t)*((∫ x:spectrum ℝ D,(x:ℝ)^a ∂μ)/U)+t*((∫ x:spectrum ℝ D,(x:ℝ)^b ∂μ)/V) at hI
  rw [←freeMoment_spectral τ hD hc.le,←freeMoment_spectral τ hD ha.le,
    ←freeMoment_spectral τ hD hb.le] at hI
  have he₁:freeMoment τ D a/U=1:=div_self hU.ne'
  have he₂:freeMoment τ D b/V=1:=div_self hV.ne'
  rw [he₁,he₂,mul_one,mul_one,sub_add_cancel] at hI
  exact (div_le_one hW).mp hI

end R587
