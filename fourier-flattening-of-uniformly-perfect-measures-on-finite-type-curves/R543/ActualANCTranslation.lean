module

public import R543.ActualEuclideanANC

@[expose] public section

namespace R543.Actual
open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def translatedMeasure {d:ℕ}(μ:Measure (EVec d))(b:EVec d):Measure (EVec d) :=
  μ.map (fun x=>x-b)

instance translatedMeasure_probability {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](b:EVec d):
    IsProbabilityMeasure (translatedMeasure μ b) :=
  inferInstanceAs (IsProbabilityMeasure (μ.map (fun x=>x-b)))

theorem translate_ball_preimage {d:ℕ}(b x:EVec d)(r:ℝ):
    (fun y:EVec d=>y-b)⁻¹' (ball x r)=ball (x+b) r := by
  ext z
  change dist (z-b) x < r ↔ dist z (x+b) < r
  rw [dist_eq_norm,dist_eq_norm,show z-b-x=z-(x+b) by abel]

theorem translate_slab_preimage {d:ℕ}(b v:EVec d)(a w:ℝ):
    (fun y:EVec d=>y-b)⁻¹' (euclideanSlab v a w) =
      euclideanSlab v (a+⟪v,b⟫) w := by
  ext z
  change |⟪v,z-b⟫-a| < w ↔ |⟪v,z⟫-(a+⟪v,b⟫)| < w
  rw [inner_sub_right,show ⟪v,z⟫-⟪v,b⟫-a=⟪v,z⟫-(a+⟪v,b⟫) by ring]

theorem wideEuclideanANC_translation {d:ℕ}(μ:Measure (EVec d))(b:EVec d)
    (c r₀:ℝ)(φ:ℝ → ℝ)(h:wideEuclideanANC μ c r₀ φ):
    wideEuclideanANC (translatedMeasure μ b) c r₀ φ := by
  intro x r hr hr₀ t ht ht1 v hv a
  unfold translatedMeasure
  rw [Measure.map_apply (by fun_prop) (measurableSet_ball.inter (euclideanSlab_measurable _ _ _)),
      Measure.map_apply (by fun_prop) measurableSet_ball,Set.preimage_inter,
      translate_ball_preimage,translate_ball_preimage,translate_slab_preimage]
  exact h (x+b) r hr hr₀ t ht ht1 v hv (a+⟪v,b⟫)

theorem fourierMeasure_translation_norm {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    (b ξ:EVec d):‖fourierMeasure (translatedMeasure μ b) ξ‖=‖fourierMeasure μ ξ‖ := by
  unfold fourierMeasure translatedMeasure
  let t:EVec d:=-(2*Real.pi)•ξ
  change ‖charFun (μ.map (fun x=>x-b)) t‖=‖charFun μ t‖
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  change ‖∫x,Complex.exp (⟪x-b,t⟫ *Complex.I) ∂μ‖=_
  simp_rw [inner_sub_left,Complex.ofReal_sub,sub_mul,Complex.exp_sub,div_eq_mul_inv]
  rw [integral_mul_const,←charFun_apply,norm_mul,norm_inv,Complex.norm_exp_ofReal_mul_I,inv_one,mul_one]

theorem localFourierMoment_translation {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ](b:EVec d)
    (m:ℕ)(R:ℝ):
    localFourierMoment (translatedMeasure μ b) m R=localFourierMoment μ m R := by
  unfold localFourierMoment
  simp_rw [fourierMeasure_translation_norm]

/-- The whole ambient theorem needed in R543, with compact support diameter
rather than a fixed centered coordinate box. The moment order precedes
both radius cutoffs and the support position. -/
theorem actual_euclidean_ANC_bounded_diameter_moment {d:ℕ}(hd:0 < d)(c:ℝ)(hc:1 ≤ c)
    (φ:ℝ → ℝ)(hφ:ancModulus φ)(η:ℝ)(hη:0 < η):
    ∃m:ℕ,0 < m∧∀r₀ > 0,∀R₀:ℕ,∃C > 0,
      ∀(μ:Measure (EVec d)) [IsProbabilityMeasure μ],
        supportedEuclideanANC μ c r₀ φ → 
        ∀b:EVec d,(∀ᵐx∂μ,dist x b ≤ (R₀:ℝ)) → 
        ∀R ≥ 1,localFourierMoment μ m R ≤ C*R^η := by
  obtain ⟨m,hm,H⟩:=actual_euclidean_ANC_moment hd (2*c+1) (by linarith)
    (fun t=>φ (t/2)) (ancModulus_half hφ) η hη
  refine ⟨m,hm,?_⟩
  intro r₀ hr₀ R₀
  obtain ⟨C,hC,h⟩ := H (r₀/2) (by positivity) R₀
  refine ⟨C,hC,?_⟩
  intro μ hProb hANC b hSupp R hR
  let ν:=translatedMeasure μ b
  have hw := wideEuclideanANC_translation μ b (2*c+1) (r₀/2) _ (wideEuclideanANC_of_supported μ hc φ hANC)
  have hν:supportedEuclideanANC ν (2*c+1) (r₀/2) (fun t=>φ (t/2)) :=
    fun x _=>hw x
  have hSupp' : ∀ᵐx∂ν,‖x‖ ≤ (R₀:ℝ) := by
    change ∀ᵐx∂μ.map (fun x=>x-b),‖x‖ ≤ (R₀:ℝ)
    rw [ae_map_iff (by fun_prop) (show MeasurableSet {x:EVec d|‖x‖ ≤ (R₀:ℝ)} from
      measurableSet_le (by fun_prop) measurable_const)]
    simpa only [dist_eq_norm] using hSupp
  simpa [ν,localFourierMoment_translation] using h ν hν hSupp' R hR

end
end R543.Actual
