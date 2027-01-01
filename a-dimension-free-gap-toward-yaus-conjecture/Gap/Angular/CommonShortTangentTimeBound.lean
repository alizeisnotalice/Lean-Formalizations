module

public import Gap.Angular.CommonShortNormalTimeBound
public import Gap.Geometry.CommonPositivePrimitiveTime
public import Gap.Core.Comparison.CommonAngle

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace TensorProduct
open scoped ContDiff InnerProductSpace Topology TensorProduct ENNReal

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι κ : Type*} [Fintype κ]

set_option maxHeartbeats 2800000 in
/-- The true tangential short score on the same sampled physical line.
The unrestricted heat source is the nonnegative common relative strain,
and the primitive time occupation is precisely the shared M9 law. -/
theorem common_short_tangent_time_bound (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) {F : ℝ → Amb n → ℝ} (m : CommonMask Q c C T 1 F)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    {η : ℝ} (hη : η ∈ Ioc 0 1) :
    let σ := Q.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    let N t x i := ∫ l in Ioc (η*t/2) (η*t),
      lineComplement (sphereBivector n x.val (ν x i)) (commonTangentialHeat Q l x.val)
    (∫⁻ t,∫⁻ x : PhysicalSphere n,ENNReal.ofReal (F t x.val*(∑ i,r x i*‖N t x i‖^2)) ∂σ ∂logTime T) ≤
      ENNReal.ofReal ((3/2)*C*s*η^(199/400 : ℝ)) *
        ENNReal.ofReal (commonPositivePrimitiveConstant c C*s) *
        ENNReal.ofReal (∫ x,commonRelativeStrain Q x ∂weighted ρ) := by
  intro σ N
  let S:=PhysicalSphere n
  let τ:=weighted ρ
  let E:=commonRelativeStrain Q
  let μ:=τ.withDensity (fun x=>ENNReal.ofReal (E x))
  let P:ℝ:=(3/2)*C*s*η^(199/400:ℝ)
  have hC:=B.hc.trans_le B.hcc
  have hP:0≤P:=by unfold P;exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) B.hs.le) (Real.rpow_nonneg hη.1.le _)
  obtain ⟨hEi,hE₀,_⟩:=common_relative_strain Q B.hs
  have hμV:μ univ=ENNReal.ofReal (∫x,E x ∂τ):=by
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal hEi hE₀]
  let : IsFiniteMeasure μ := ⟨by rw [hμV];exact ENNReal.ofReal_lt_top⟩
  have hμ:∀ᵐ x ∂μ,‖x‖=Real.sqrt n:=(withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let : IsFiniteMeasure Q.law := ⟨(Q.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hm : MeasurableSet {x : Amb n | ‖x‖ = Real.sqrt n} := isClosed_eq continuous_norm continuous_const |>.measurableSet
  have hMap : σ.map (Subtype.val : S → Amb n) = Q.law :=
    (map_comap_subtypeVal hm Q.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  let J:=fun t:ℝ=>centralBand c C s Q.scale t
  have hJ (t:ℝ):MeasurableSet (J t):=Transport.band_measurable Q B.hs.le c C t
  have hH (t:ℝ) (ht:t∈Ioc 0 T) (x:S):
      ENNReal.ofReal (∫ l in Ioc (η*t/2) (η*t), stressHeatApply τ E l x.val) ≤ positiveStressPrimitive μ t x.val:=by
    let l₀:=η*t/2
    let u:=η*t
    have hl₀:0<l₀:=half_pos (mul_pos hη.1 ht.1)
    have hlu:l₀≤u:=by dsimp [l₀,u] at hl₀ ⊢;linarith only [hl₀]
    have hut:u≤t:=mul_le_of_le_one_left ht.1.le hη.2
    have hCont : ContinuousOn (fun l=>stressHeatApply τ E l x.val) (Icc l₀ u) := by
      intro l hl
      exact (heat_integral_hasDerivAt hn (hl₀.trans_le hl.1) x.2 pair.2.2.1.2.1 hEi).continuousAt.continuousWithinAt
    have hInt:IntegrableOn (fun l=>stressHeatApply τ E l x.val) (Ioc l₀ u) :=
      (hCont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hPos:∀ᵐ l ∂volume.restrict (Ioc l₀ u),0≤stressHeatApply τ E l x.val:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
      exact stressHeatApply_nonneg hn (hl₀.trans hl.1) x.2 pair.2.2.1.2.1 hE₀
    rw [ofReal_integral_eq_lintegral_ofReal hInt hPos]
    unfold positiveStressPrimitive
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (fun l hl=>hl₀.trans hl.1))
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc l₀ u) measurableSet_Ioc] with l hl
    rw [timeKernel_eq_one (hl₀.trans hl.1) (hl.2.trans hut),ENNReal.ofReal_one,one_mul,
      lintegral_positiveKernel_eq hn hμ (hl₀.trans hl.1) x.2,
      measureHeat_withDensity_real hEi.aemeasurable hE₀]
  have hPoint (t:ℝ)(ht:t∈Ioc 0 T)(x:S):
      ENNReal.ofReal (F t x.val*(∑i,r x i*‖N t x i‖^2)) ≤
        ENNReal.ofReal P*((J t).indicator (positiveStressPrimitive μ t) x.val):=by
    by_cases hx:x.val∈J t
    · rw [indicator_of_mem hx]
      let H:=∫ l in Ioc (η*t/2) (η*t),stressHeatApply τ E l x.val
      have hHt:0≤H:=by
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (η*t/2) (η*t)) measurableSet_Ioc] with l hl
        exact stressHeatApply_nonneg hn ((half_pos (mul_pos hη.1 ht.1)).trans hl.1) x.2 pair.2.2.1.2.1 hE₀
      have hScore (i:κ):‖N t x i‖^2≤P*H:=by
        exact (common_short_projected_score Q B.hs hC ht.1 hη (B.time ht).1 (B.time ht).2 x.2 hx.2
          (norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2)).2
      have hSum:(∑i,r x i*‖N t x i‖^2)≤P*H:=by
        calc
          _≤∑i,r x i*(P*H):=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hScore i) ((hr x).1 i)
          _=_:=by rw [←Finset.sum_mul,(hr x).2,one_mul]
      have hR:F t x.val*(∑i,r x i*‖N t x i‖^2)≤P*H:=
        (mul_le_of_le_one_left (Finset.sum_nonneg fun i _=>mul_nonneg ((hr x).1 i) (sq_nonneg _)) ((m.mask t ht).sup x.val x.2)).trans hSum
      exact (ENNReal.ofReal_le_ofReal hR).trans (by rw [ENNReal.ofReal_mul hP];exact mul_le_mul_right (hH t ht x) _)
    · rw [indicator_of_notMem hx,(m.mask t ht).van _ x.2 hx,zero_mul,ENNReal.ofReal_zero,mul_zero]
  have hPt (t:ℝ)(ht:t∈Ioc 0 T):
      (∫⁻ x:S,ENNReal.ofReal (F t x.val*(∑i,r x i*‖N t x i‖^2)) ∂σ) ≤
        ENNReal.ofReal P*(∫⁻x,positiveStressPrimitive μ t x ∂Q.law.restrict (J t)):=by
    refine (lintegral_mono (hPoint t ht)).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hh : Measurable ((J t).indicator (positiveStressPrimitive μ t)) :=
      (positiveStressPrimitive_measurable hn μ t).indicator (hJ t)
    change ENNReal.ofReal P*(∫⁻ x:S,((J t).indicator (positiveStressPrimitive μ t)) (Subtype.val x) ∂σ)=_
    rw [←lintegral_map hh measurable_subtypeVal,hMap,lintegral_indicator (hJ t)]
  refine (lintegral_mono_ae (ae_time T |>.mono hPt)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have H:=common_positive_primitive_pair_time Q B.hs B.hc B.hcc m.hT m.hTU m.small hμ
  rw [hμV] at H
  exact (mul_le_mul_right H _).trans_eq (by unfold P;ring)

end YauGap.Geometry
