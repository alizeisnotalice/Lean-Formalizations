module

public import R543.ActualUniformSegment

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace BigOperators Classical Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def scalarProjection {d:ℕ}(v y:EVec d):ℝ := ⟪v,y⟫

theorem scalarProjection_continuous {d:ℕ}(v:EVec d) : Continuous (scalarProjection v) := by
  unfold scalarProjection;fun_prop

theorem scalarProjection_lipschitz {d:ℕ}(v:EVec d)(hv:‖v‖=1)(x y:EVec d):
    |scalarProjection v x-scalarProjection v y| ≤ dist x y := by
  unfold scalarProjection
  rw [←inner_sub_right,dist_eq_norm]
  simpa [hv] using abs_real_inner_le_norm v (x-y)

def arcExtension {d:ℕ}(μ:Measure (EVec d))(A:Set (EVec d))(v:EVec d):Measure ℝ :=
    (μ.prod uniformSegmentInput).map (fun p=>scalarProjection v p.1+infDist p.1 A*p.2)

instance arcExtension_probability {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (A:Set (EVec d))(v:EVec d):IsProbabilityMeasure (arcExtension μ A v) :=
  inferInstanceAs (IsProbabilityMeasure ((μ.prod uniformSegmentInput).map (fun p=>scalarProjection v p.1+infDist p.1 A*p.2)))

theorem arcExtension_map_measurable {d:ℕ}(A:Set (EVec d))(v:EVec d):
    Measurable (fun p:EVec d×ℝ=>scalarProjection v p.1+infDist p.1 A*p.2) := by
  have hp:Measurable (fun p:EVec d×ℝ=>scalarProjection v p.1):= (scalarProjection_continuous v).measurable.comp measurable_fst
  have hl:Measurable (fun p:EVec d×ℝ=>infDist p.1 A):= (Metric.lipschitz_infDist_pt (s:=A)).continuous.measurable.comp measurable_fst
  exact hp.add (hl.mul measurable_snd)

theorem arcExtension_apply {d:ℕ}(μ:Measure (EVec d))(A:Set (EVec d))(v:EVec d)
    (S:Set ℝ)(hS:MeasurableSet S):
    arcExtension μ A v S = ∫⁻y,conditionalUniform (scalarProjection v y) (infDist y A) S ∂μ := by
  unfold arcExtension
  rw [Measure.map_apply (arcExtension_map_measurable A v) hS,
      Measure.prod_apply (arcExtension_map_measurable A v hS)]
  apply lintegral_congr
  intro y
  symm
  exact Measure.map_apply (by fun_prop) hS

theorem conditionalUniform_section_measurable {d:ℕ}(A:Set (EVec d))(v:EVec d)
    (S:Set ℝ)(hS:MeasurableSet S):
    Measurable (fun y=>conditionalUniform (scalarProjection v y) (infDist y A) S) := by
  have he : (fun y=>conditionalUniform (scalarProjection v y) (infDist y A) S) =
      (fun y=>uniformSegmentInput (Prod.mk y ⁻¹' ((fun p:EVec d×ℝ=>scalarProjection v p.1+infDist p.1 A*p.2) ⁻¹' S))) := by
    funext y
    exact Measure.map_apply (by fun_prop) hS
  rw [he]
  exact measurable_measure_prodMk_left (ν:=uniformSegmentInput) (arcExtension_map_measurable A v hS)

/-- The extension dominates each actual positive restricted arc measure
after projection, since there is exactly zero displacement on the arc. -/
theorem arcExtension_dominates {d:ℕ}(μ ν:Measure (EVec d))(A:Set (EVec d))(v:EVec d)
    (hA:MeasurableSet A)(hν:ν ≤ μ.restrict A):
    ν.map (scalarProjection v) ≤ arcExtension μ A v := by
  apply Measure.le_iff.mpr
  intro S hS
  let p:=scalarProjection v
  let T:=p⁻¹' S∩A
  have hMeas : MeasurableSet T:=((scalarProjection_continuous v).measurable hS).inter hA
  rw [Measure.map_apply (scalarProjection_continuous v).measurable hS,arcExtension_apply μ A v S hS]
  refine (hν _).trans ?_
  rw [Measure.restrict_apply (show MeasurableSet (p⁻¹' S) from (scalarProjection_continuous v).measurable hS)]
  change μ T ≤ _
  rw [←lintegral_indicator_one hMeas]
  apply lintegral_mono
  intro y
  by_cases hy:y∈T
  · have hZ:infDist y A=0:=infDist_zero_of_mem hy.2
    change T.indicator (1:EVec d → ℝ≥0∞) y ≤ conditionalUniform (scalarProjection v y) (infDist y A) S
    rw [hZ]
    rw [Set.indicator_of_mem hy,Pi.one_apply]
    have hyS : scalarProjection v y∈S:=hy.1
    unfold conditionalUniform
    rw [Measure.map_apply (by fun_prop) hS]
    have he:(fun u:ℝ=>scalarProjection v y+0*u)⁻¹' S=univ:=by ext u;simp [hyS]
    rw [he,measure_univ]
  · rw [Set.indicator_of_notMem hy]
    exact bot_le

/-- Points near the arc whose random output can enter a small interval. -/
def contributingNear {d:ℕ}(A:Set (EVec d))(v:EVec d)(b r t:ℝ):Set (EVec d) :=
  {y | infDist y A ≤ Real.sqrt t*r ∧ |scalarProjection v y-b| < t*r+infDist y A}

theorem contributingNear_measurable {d:ℕ}(A:Set (EVec d))(v:EVec d)(b r t:ℝ):
    MeasurableSet (contributingNear A v b r t) := by
  have hp:Continuous (scalarProjection v):=scalarProjection_continuous v
  have hl:Continuous (fun x:EVec d=>infDist x A):=(Metric.lipschitz_infDist_pt (s:=A)).continuous
  have h₁:Measurable (fun y:EVec d=>|scalarProjection v y-b|):=(hp.measurable.sub measurable_const).abs
  have h₂:Measurable (fun y:EVec d=>t*r+infDist y A):=measurable_const.add hl.measurable
  exact (measurableSet_le hl.measurable measurable_const).inter (measurableSet_lt h₁ h₂)

theorem contributingNear_diameter {d:ℕ}(A:Set (EVec d))(hA:IsCompact A)(hAn:A.Nonempty)
    (v:EVec d)(hv:‖v‖=1)(hInv:∀x∈A,∀y∈A,dist x y ≤ 2*|scalarProjection v x-scalarProjection v y|)
    (b r t:ℝ)(hr:0 < r)(ht:0 < t)(ht1:t < 1)
    {x y:EVec d}(hx:x∈contributingNear A v b r t)(hy:y∈contributingNear A v b r t):
    dist x y ≤ 14*(Real.sqrt t*r) := by
  let s:=Real.sqrt t*r
  have hs:0 < s:=by unfold s;positivity
  have htS : t*r ≤ s:=by
    have h:=Real.sqrt_le_sqrt ht1.le
    rw [Real.sqrt_one] at h
    nlinarith [Real.sq_sqrt ht.le,mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr h)]
  obtain ⟨z,hz,hzx⟩:=hA.exists_infDist_eq_dist hAn x
  obtain ⟨w,hw,hwy⟩:=hA.exists_infDist_eq_dist hAn y
  have hdx:dist x z ≤ s:=hzx ▸ hx.1
  have hdy:dist y w ≤ s:=hwy ▸ hy.1
  have hzProj : |scalarProjection v z-b| ≤ 3*s := by
    have hh:=scalarProjection_lipschitz v hv z x
    rw [dist_comm z x] at hh
    have hh' : |scalarProjection v x-b| ≤ 2*s:=by linarith [hx.1,hx.2]
    have htri:=abs_add_le (scalarProjection v z-scalarProjection v x) (scalarProjection v x-b)
    rw [show scalarProjection v z-scalarProjection v x+(scalarProjection v x-b)=scalarProjection v z-b by ring] at htri
    linarith
  have hwProj : |scalarProjection v w-b| ≤ 3*s := by
    have hh:=scalarProjection_lipschitz v hv w y
    rw [dist_comm w y] at hh
    have hh' : |scalarProjection v y-b| ≤ 2*s:=by linarith [hy.1,hy.2]
    have htri:=abs_add_le (scalarProjection v w-scalarProjection v y) (scalarProjection v y-b)
    rw [show scalarProjection v w-scalarProjection v y+(scalarProjection v y-b)=scalarProjection v w-b by ring] at htri
    linarith
  have hzw:=hInv z hz w hw
  have htri:=abs_add_le (scalarProjection v z-b) (-(scalarProjection v w-b))
  rw [abs_neg,show scalarProjection v z-b+ -(scalarProjection v w-b)=scalarProjection v z-scalarProjection v w by ring] at htri
  have hh:=dist_triangle x z y
  have hh' := dist_triangle z w y
  rw [dist_comm w y] at hh'
  linarith

theorem arcExtension_near_large {d:ℕ}(A:Set (EVec d))(v:EVec d)(hv:‖v‖=1)
    (b r t:ℝ)(hr:0 < r)(ht:0 < t)(ht1:t < 1)(hsmall:16*(Real.sqrt t*r) ≤ r)
    {x:EVec d}(hx:x∈contributingNear A v b r t)(y:EVec d)(hy:y∈ball x r):
    conditionalUniform (scalarProjection v y) (infDist y A) (ball b (25*r))=1 := by
  have hdist:dist y x < r:=hy
  have hS:0 < Real.sqrt t*r:=mul_pos (Real.sqrt_pos.mpr ht) hr
  have htS : t*r ≤ Real.sqrt t*r:=by
    have h:=Real.sqrt_le_sqrt ht1.le
    rw [Real.sqrt_one] at h
    nlinarith [Real.sq_sqrt ht.le,mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr h)]
  have hyProj := scalarProjection_lipschitz v hv y x
  have htri := abs_add_le (scalarProjection v y-scalarProjection v x) (scalarProjection v x-b)
  rw [show scalarProjection v y-scalarProjection v x+(scalarProjection v x-b)=scalarProjection v y-b by ring] at htri
  have hL:=infDist_le_infDist_add_dist (x:=y) (y:=x) (s:=A)
  apply conditionalUniform_big _ _ _ _ infDist_nonneg
  linarith [hx.1,hx.2]

/-- Full positive extended probability: uniform relative interval decay
without imposing reverse doubling on the arc restriction. -/
theorem arcExtension_line_decay {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (A:Set (EVec d))(hA:IsCompact A)(hAn:A.Nonempty)
    (v:EVec d)(hv:‖v‖=1)(hInv:∀x∈A,∀y∈A,dist x y ≤ 2*|scalarProjection v x-scalarProjection v y|)
    {D β a r₀:ℝ}(hcut:2*r₀ ≤ a)(hD:1 < D)(hβ:0 < β)(hβ1:β<1)
    (hUP:uniformlyPerfect μ D β)(hSep:supportSeparated μ a):
    lineWideDecay (arcExtension μ A v) 25 r₀
      (β⁻¹*16^(reverseExponent D β)+2+256^(min 1 (reverseExponent D β)/2))
      (min 1 (reverseExponent D β)/2) := by
  intro b r hr hr₀ t ht ht1
  let δ:=reverseExponent D β
  let α:=min 1 δ/2
  let C:=β⁻¹*16^δ+2+256^α
  let s:=Real.sqrt t*r
  have hδ:0 < δ:=reverseExponent_pos hD hβ hβ1
  have hα:0 < α:=by unfold α;positivity
  have hαδ:α ≤ δ/2 := by unfold α; linarith [min_le_right (1:ℝ) δ]
  have hαhalf:α ≤ 1/2 := by unfold α;linarith [min_le_left (1:ℝ) δ]
  have hS:0 < s:=by unfold s;positivity
  have hC:0 ≤ C:=by unfold C;positivity
  have htS:Real.sqrt t ≤ t^α:=by rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_ge ht ht1.le hαhalf
  by_cases hsmall:16*s ≤ r
  · let U:=contributingNear A v b r t
    have hNear : μ U ≤ ENNReal.ofReal (β⁻¹*16^δ*t^α)*arcExtension μ A v (ball b (25*r)) := by
      by_cases hu:U.Nonempty
      · obtain ⟨x,hx⟩:=hu
        have hsub:U ⊆ ball x (16*s) := by
          intro y hy
          have hD' := contributingNear_diameter A hA hAn v hv hInv b r t hr ht ht1 hy hx
          exact mem_ball.mpr (by change dist y x < 16*s;change dist y x ≤ 14*s at hD';linarith)
        have hPow := uniformlyPerfect_power μ hD hβ hβ1 hUP hSep x (show 0 < 16*s by positivity) hsmall (by linarith)
        have hL : μ (ball x r) ≤ arcExtension μ A v (ball b (25*r)) := by
          rw [arcExtension_apply _ _ _ _ measurableSet_ball,←lintegral_indicator_one measurableSet_ball]
          apply lintegral_mono
          intro y
          by_cases hy:y∈ball x r
          · rw [Set.indicator_of_mem hy,Pi.one_apply]
            change 1 ≤ conditionalUniform (scalarProjection v y) (infDist y A) (ball b (25*r))
            rw [arcExtension_near_large A v hv b r t hr ht ht1 hsmall hx y hy]
          · rw [Set.indicator_of_notMem hy];exact bot_le
        have hCoeff : β⁻¹*((16*s)/r)^δ ≤ β⁻¹*16^δ*t^α := by
          have he :(16*s)/r=16*Real.sqrt t:=by unfold s;field_simp [hr.ne'] <;> ring
          rw [he,Real.mul_rpow (by norm_num) (Real.sqrt_nonneg t),Real.sqrt_eq_rpow,←Real.rpow_mul ht.le]
          rw [←mul_assoc]
          have hh:t^((1/2:ℝ)*δ) ≤ t^α :=Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith)
          exact mul_le_mul_of_nonneg_left hh (by positivity)
        refine (measure_mono hsub).trans (hPow.trans ?_)
        exact mul_le_mul_of_nonneg (ENNReal.ofReal_le_ofReal hCoeff) hL (by positivity) (by positivity)
      · rw [Set.not_nonempty_iff_eq_empty.mp hu,measure_empty];exact bot_le
    have hPoint (y:EVec d) : conditionalUniform (scalarProjection v y) (infDist y A) (ball b (t*r)) ≤ 
        U.indicator (fun _=>1) y+ENNReal.ofReal (2*Real.sqrt t)*
          conditionalUniform (scalarProjection v y) (infDist y A) (ball b (25*r)) := by
      by_cases hy:y∈U
      · rw [Set.indicator_of_mem hy]
        exact prob_le_one.trans (le_add_of_nonneg_right bot_le)
      · rw [Set.indicator_of_notMem hy,zero_add]
        by_cases hdist:infDist y A ≤ s
        · have hmiss:t*r+infDist y A ≤ |scalarProjection v y-b| := by
            by_contra! hh
            exact hy ⟨hdist,hh⟩
          rw [conditionalUniform_miss _ _ _ _ infDist_nonneg hmiss];exact bot_le
        · exact conditionalUniform_far_ratio hr ht ht1 (lt_of_not_ge hdist)
    have h1:Measurable (U.indicator (fun _=>1):EVec d → ℝ≥0∞) :=
      measurable_const.indicator (contributingNear_measurable A v b r t)
    have h2:=conditionalUniform_section_measurable A v (ball b (25*r)) measurableSet_ball
    have hU:MeasurableSet U:=contributingNear_measurable A v b r t
    have hInt:(∫⁻ y,U.indicator (fun _=>1) y ∂μ)=μ U:=lintegral_indicator_one hU
    have hTot := lintegral_mono (μ:=μ) hPoint
    rw [lintegral_add_left h1,hInt,
        lintegral_const_mul _ h2,←arcExtension_apply μ A v _ measurableSet_ball,
        ←arcExtension_apply μ A v _ measurableSet_ball] at hTot
    change arcExtension μ A v (ball b (t*r)) ≤ ENNReal.ofReal (C*t^α)*_
    refine hTot.trans ((add_le_add hNear (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left htS (show 0 ≤ (2:ℝ) by norm_num))) _)).trans ?_)
    rw [←add_mul,←ENNReal.ofReal_add (show 0 ≤ β⁻¹*16^δ*t^α by positivity) (show 0 ≤ 2*t^α by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    unfold C
    nlinarith [mul_nonneg (Real.rpow_nonneg ht.le α) (Real.rpow_nonneg (by norm_num : 0 ≤ (256:ℝ)) α)]
  · have htL : (1/256:ℝ) ≤ t := by
      have hr' : (1/16:ℝ) ≤ Real.sqrt t:=by unfold s at hsmall; nlinarith
      nlinarith [Real.sq_sqrt ht.le,sq_nonneg (Real.sqrt t-1/16)]
    have hfac : 1 ≤ C*t^α := by
      have hpow:=Real.rpow_le_rpow (by norm_num : 0 ≤ (1/256:ℝ)) htL hα.le
      have he : (256:ℝ)^α*(1/256:ℝ)^α=1 := by rw [←Real.mul_rpow (by norm_num) (by norm_num),show (256:ℝ)*(1/256)=1 by norm_num,Real.one_rpow]
      have hh:1 ≤ (256:ℝ)^α*t^α:=he ▸ mul_le_mul_of_nonneg_left hpow (by positivity)
      exact hh.trans (mul_le_mul_of_nonneg_right (by unfold C; nlinarith [show 0 ≤ β⁻¹*16^δ by positivity]) (Real.rpow_nonneg ht.le _))
    have hCoeff : (1:ℝ≥0∞) ≤ ENNReal.ofReal (C*t^α) := by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hfac
    change arcExtension μ A v (ball b (t*r)) ≤ ENNReal.ofReal (C*t^α)*_
    have hsub:ball b (t*r) ⊆ ball b (25*r):=ball_subset_ball (by nlinarith)
    refine (measure_mono hsub).trans ?_
    exact (one_mul _).symm.trans_le (mul_le_mul_left hCoeff _)

end
end R543.Actual
