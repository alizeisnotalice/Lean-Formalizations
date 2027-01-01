module

public import Gap.Recovery.Section10.ActualPhaseMarkerMovement

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

namespace RecoveryRetainedSelection
theorem sec10_marker_movement_squared_uniform (c:ℕ→ℝ) (hc:∀j,0<c j) (j:ℕ):
    ∃ C≥0,∀ {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
    {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
    {J k:ℕ}{K T α:ℝ}(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hj:j∈Finset.Icc 2 J)(hK:0<K),∀i∈P.indices,∀t∈Ioc 0 T,
      Transport.Range (P.Q i) (1/8) 16 T→
      ∀h∈Ioc (0:ℝ) 1,∀{m:Amb (I k).dim→ℝ}{dm:Amb (I k).dim→Amb (I k).dim},
      VolumeHOne m dm→
      (∫ y,∫ x,kernel (I k).dim (h*t) x y*(m x-m y)^2∂round (I k).dim
        ∂P.sec10MarkerStartingLaw i t)≤C*h^(49/100:ℝ)*
        ((r.s k)*(∫x,‖dm x‖^2∂round (I k).dim)):=by
  let a:=c j*(1/4:ℝ)^4
  have ha:0<a:=mul_pos (hc j) (by norm_num)
  obtain ⟨D,hD,hFor⟩:=actual_recovery_forward_heat (c:=(1/8:ℝ)) (C:=16)
    (K:=a⁻¹) (by norm_num) (by norm_num) (inv_nonneg.mpr ha.le)
  let H:= (2+2/(1-(2:ℝ)^(-((1-(51/100:ℝ))/2)))^2)*D
  refine ⟨H,by dsimp [H];positivity,?_⟩
  intro I B r p L Nmin J k K T α P hj hK i hi t ht hR h hh m dm hm
  let n:=(I k).dim
  let μ:=P.sec10MarkerStartingLaw i t
  let ν:= (P.Q i).law.restrict (centralBand (1/8) 16 (r.s k) (P.Q i).scale t)
  let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
  let _ : IsFiniteMeasure (P.Q i).law := Transport.law_finite _ (r.scale_pos k).le
  let _ : IsFiniteMeasure ν:=by unfold ν;infer_instance
  let _ : IsFiniteMeasure (ENNReal.ofReal a⁻¹ • ν):=⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hDom:μ≤ENNReal.ofReal a⁻¹ • ν:=P.sec10MarkerStartingLaw_dom hj hK i hi t
  let _ : IsFiniteMeasure μ:=isFiniteMeasure_of_le _ hDom
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hμ:∀ᵐy∂μ,‖y‖=Real.sqrt n:=(withDensity_absolutelyContinuous _ _).ae_le (I k).pair.2.2.1.2.1
  have hAc:μ≪round n:=(withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le_smul (p k).weighted_le)
  let D₁:=D*(r.s k/t)*t^(51/100:ℝ)
  have hD₁:0≤D₁:=mul_nonneg (mul_nonneg hD (div_nonneg (r.scale_pos k).le ht.1.le)) (Real.rpow_nonneg ht.1.le _)
  have hDensity (l:ℝ)(hl:0<l)(hlt:l≤t)(x:Amb n)(hx:‖x‖=Real.sqrt n):
      (∫y,kernel n l y x∂μ)≤D₁*l^(-(51/100:ℝ)):=by
    have H₀:=(hFor hn (P.Q i) (r.scale_pos k) ht.1 (hR.time ht).1 (hR.time ht).2 hDom ⟨hl,hlt⟩ hx).1
    simp_rw [kernel_symm l _ x]
    apply H₀.trans_eq
    dsimp [D₁]
    rw [Real.div_rpow ht.1.le hl.le,Real.rpow_neg hl.le,div_eq_mul_inv]
    ring
  obtain ⟨_,hMove⟩:=round_heat_displacement_trace_weak hn hμ hAc hm hD₁
    (by norm_num: (51/100:ℝ)<1) (mul_pos hh.1 ht.1)
    (mul_le_of_le_one_left ht.1.le hh.2) hDensity
  simp_rw [kernel_symm (h*t) _ _]
  apply hMove.trans_eq
  have hDcalc:D₁*(h*t)^(1-(51/100:ℝ))=D*h^(49/100:ℝ)*r.s k:=by
    dsimp [D₁]
    rw [show (1-(51/100:ℝ))=(49/100:ℝ) by norm_num,Real.mul_rpow hh.1.le ht.1.le]
    have hT:t^(51/100:ℝ)*t^(49/100:ℝ)=t:=by
      rw [←Real.rpow_add ht.1,show (51/100:ℝ)+49/100=1 by norm_num,Real.rpow_one]
    calc
      _ = D*h^(49/100:ℝ)*(r.s k/t)*(t^(51/100:ℝ)*t^(49/100:ℝ)):=by ring
      _ = _ :=by rw [hT];field_simp [ht.1.ne']
  let q:ℝ := (2+2/(1-(2:ℝ)^(-((1-(51/100:ℝ))/2)))^2)
  change q*D₁*(h*t)^(1-(51/100:ℝ))*(∫ x,‖dm x‖^2∂round n)=
      (q*D)*h^(49/100:ℝ)*(r.s k*(∫ x,‖dm x‖^2∂round n))
  rw [mul_assoc q D₁ _,hDcalc]
  ring

end RecoveryRetainedSelection

end YauGap.Recovery
