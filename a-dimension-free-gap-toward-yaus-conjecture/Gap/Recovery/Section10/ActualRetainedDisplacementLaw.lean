module

public import Gap.Recovery.Section10.ActualDisplacementKernel

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit
open scoped ENNReal ContDiff NNReal Topology

namespace RecoveryGradientList

variable {n : ℕ}{ι : Type*}(L : RecoveryGradientList n ι)
local instance (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

def displacementActivation (i : ι)(t : ℝ)(y : Amb n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (L.a i (t,y)))

theorem displacementActivation_sq (i : ι)(t : ℝ)(y : Amb n) :
    (L.displacementActivation i t y)^2=ENNReal.ofReal (L.a i (t,y)):=by
  unfold displacementActivation
  rw [←ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  by_cases h:0≤L.a i (t,y)
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h),zero_pow (by norm_num:2≠0),
      ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]

theorem displacementActivation_measurable (i : ι):
    Measurable (fun p : ℝ×(Amb n×Amb n)=>L.displacementActivation i p.1 p.2.1):=
  (Real.continuous_sqrt.measurable.comp ((L.a_measurable i).comp (measurable_fst.prodMk measurable_snd.fst))).ennreal_ofReal

theorem displacement_mass_activation :
    L.mass=∑i∈L.indices,L.weight i*∫⁻t,∫⁻y,(L.displacementActivation i t y)^2∂weighted L.ρ∂logTime L.T:=by
  unfold mass recoveryBracket
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply lintegral_congr
  intro t
  change (L.patch i t) Set.univ = _
  unfold patch recoveryPatchLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lintegral_congr
  intro y
  exact (L.displacementActivation_sq i t y).symm

theorem physical_kernel_density_insert (i : ι)(t : ℝ)
    (F : Amb n → Amb n → ℝ≥0∞)(hF:Measurable (Function.uncurry F)):
    (∫⁻ y,∫⁻ x,F y x∂round n∂L.patch i t) =
    ∫⁻ y,∫⁻ x,(L.displacementActivation i t y)^2*F y x∂round n∂weighted L.ρ:=by
  have hA : Measurable (fun y=>ENNReal.ofReal (L.a i (t,y))):=
    ((L.a_measurable i).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  unfold patch recoveryPatchLaw
  have hFI : Measurable (fun y => ∫⁻ x, F y x ∂round n) := hF.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hA hFI]
  apply lintegral_congr
  intro y
  change ENNReal.ofReal (L.a i (t,y)) * (∫⁻ x, F y x ∂round n) = _
  have hFy : Measurable (F y) := hF.comp (measurable_const.prodMk measurable_id)
  rw [←lintegral_const_mul _ hFy,L.displacementActivation_sq]

set_option maxHeartbeats 600000 in
theorem actual_displacement_eq_kernel (hn : 0<n){r:ℝ}(hr : 0<r)(d:ℝ):
    L.displacement d r=
      ∑i∈L.indices,L.weight i*∫⁻t,∫⁻y,∫⁻x,
        ENNReal.ofReal (kernel n (r*t) x y)*(L.displacementActivation i t y)^2*
        (if d < |L.f i x-L.f i y| then 1 else 0) ∂round n∂weighted L.ρ∂logTime L.T:=by
  unfold displacement recoveryBracket
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply lintegral_congr_ae
  filter_upwards [logTime_ae_pos L.T] with t ht
  rw [L.displacementRow_kernel hn i ht hr d]
  let K : Amb n × Amb n → ℝ≥0∞ := fun p=>ENNReal.ofReal (kernel n (r*t) p.2 p.1)
  let U : Amb n × Amb n → ℝ := fun p=>L.f i p.2-L.f i p.1
  let G : Amb n × Amb n → ℝ≥0∞ := fun p=>if d < |U p| then 1 else 0
  have hK : Measurable K := ((measurable_round_kernel n).comp
    (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  have hU : Measurable U := ((L.f_smooth i).continuous.measurable.comp measurable_snd).sub
    ((L.f_smooth i).continuous.measurable.comp measurable_fst)
  have hAbs : Measurable (fun p=>|U p|):=continuous_abs.measurable.comp hU
  have hG : Measurable G := measurable_const.ite (measurableSet_lt measurable_const hAbs) measurable_const
  let F : Amb n→Amb n→ℝ≥0∞:=fun y x=>K (y,x)*G (y,x)
  have hF:Measurable (Function.uncurry F):=hK.mul hG
  change (∫⁻y,∫⁻x,F y x∂round n∂L.patch i t)=_
  rw [L.physical_kernel_density_insert i t F hF]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  change (L.displacementActivation i t y)^2*(K (y,x)*G (y,x)) =
    K (y,x)*(L.displacementActivation i t y)^2*G (y,x)
  rw [←mul_assoc,mul_comm ((L.displacementActivation i t y)^2) (K (y,x))]

/-- The very same actual detector law is the scalar pushforward of its
physical activation, with no reformulation of the M:28 event. -/
theorem displacement_pushforward (hn : 0<n){r:ℝ}(hr : 0<r)(d:ℝ):
    L.displacement d r=
      roundHeatDisplacementLaw L.indices L.weight L.T (weighted L.ρ)
        L.displacementActivation L.f r {z|d < |z|}:=by
  rw [actual_displacement_eq_kernel L hn hr d]
  exact (heatDisplacementLaw_tail L.indices L.weight L.T (round n) (weighted L.ρ)
    (fun t x y=>ENNReal.ofReal (kernel n t x y)) L.displacementActivation L.f r
    (measurable_round_kernel_lintegral n r) L.displacementActivation_measurable
    (fun i=>(L.f_smooth i).continuous.measurable) d).symm

end RecoveryGradientList

namespace RecoveryRetainedSelection
variable {I : ℕ→Input}{B : ℝ}{r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal}{Nmin : ℕ→ℕ}{j J k : ℕ}{K T α : ℝ}
  {c : ℕ→ℝ}{hc : ∀ j,0<c j}
  (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

theorem displacementActivation_exact (i : ℕ)(t : ℝ)(y : Amb (I k).dim):
    P.list.displacementActivation i t y =
      ENNReal.ofReal (activatedFactor K (P.ctx i t y)):=by
  change ENNReal.ofReal (Real.sqrt ((activatedFactor K (P.ctx i t y))^2))=_
  rw [Real.sqrt_sq (show 0≤activatedFactor K (P.ctx i t y) from by unfold activatedFactor; exact risingCutoff_nonneg ..)]

end RecoveryRetainedSelection

end YauGap.Recovery
