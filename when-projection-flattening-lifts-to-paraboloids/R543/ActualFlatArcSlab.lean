module

public import R543.ActualFlatNormal
public import R543.ActualHalfArcRegular
public import R543.ActualThinSlabBound

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

variable {d:ℕ}{γ:ℝ→ EVec d}{a b t₀:ℝ}{m:ℕ}

/-- Uniform projected length produces the actual lower slab mass on the
fixed graph, independent of which finite moment will be tested. -/
theorem halfArc_flat_slab_lower (P:HalfMotionData d γ a b t₀ m)(hEnd:a=t₀ ∨ b=t₀)
    (θ:EVec d){N:ℕ}(hN:0< N){C:ℝ}(hC:1≤ C)
    (hFlat:∀s∈Icc (halfLeft P) (halfRight P),|⟪θ,halfGraph P s-γ t₀⟫|≤ C*|s-halfProjection P t₀|^N):
    ∃r₀>0,∃c>0,∀r>0,r≤ r₀→
      c*r^(1/(N:ℝ))≤(halfArcLaw P).real {x| |⟪θ,x-γ t₀⟫|< r} :=by
  have hL:=halfArcLength_pos P
  have hC0:0< C:=zero_lt_one.trans_le hC
  let r₀:=2*C*halfArcLength P^N
  let c:ℝ:=(2*C) ^ (-(1/(N:ℝ))) / halfArcLength P
  have hc:0< c:=by unfold c;positivity
  refine ⟨r₀,by unfold r₀;positivity,c,hc,?_⟩
  intro r hr hr₀
  let u:ℝ:=(r/(2*C))^(1/(N:ℝ))
  have hu:0< u:=by unfold u;positivity
  have huN:u^N=r/(2*C):=by
    unfold u
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),
      show (1/(N:ℝ))*(N:ℝ)=1 by field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne'],Real.rpow_one]
  have huL:u≤ halfArcLength P:=by
    have hh:u^N≤ halfArcLength P^N:=by rw [huN];exact (div_le_iff₀ (by positivity)).mpr (by unfold r₀ at hr₀;simpa [mul_comm] using hr₀)
    exact le_of_pow_le_pow_left₀ hN.ne' hL.le hh
  let S:={x:EVec d| |⟪θ,x-γ t₀⟫|< r}
  have hS:MeasurableSet S:=measurableSet_lt (continuous_const.inner (continuous_id.sub continuous_const)).abs.measurable measurable_const
  have hLen:ENNReal.ofReal u≤ volume ((halfGraph P ⁻¹' S)∩Icc (halfLeft P) (halfRight P)):=by
    rcases hEnd with h|h
    · have hSub:Icc (halfLeft P) (halfLeft P+u)⊆halfGraph P ⁻¹' S∩Icc (halfLeft P) (halfRight P):=by
        intro s hs
        have hsI:s∈Icc (halfLeft P) (halfRight P):=⟨hs.1,by unfold halfArcLength at huL;linarith [hs.2]⟩
        refine ⟨?_,hsI⟩
        have hdist:|s-halfProjection P t₀|≤ u:=by rw [show halfProjection P t₀=halfLeft P from congrArg (halfProjection P) h.symm,abs_of_nonneg (sub_nonneg.mpr hs.1)];linarith [hs.2]
        exact (hFlat s hsI).trans_lt ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdist _) hC0.le).trans_lt
          (by rw [huN];field_simp [hC0.ne'];linarith))
      refine (show ENNReal.ofReal u≤ volume (Icc (halfLeft P) (halfLeft P+u)) by rw [Real.volume_Icc,show halfLeft P+u-halfLeft P=u by ring]).trans (measure_mono hSub)
    · have hSub:Icc (halfRight P-u) (halfRight P)⊆halfGraph P ⁻¹' S∩Icc (halfLeft P) (halfRight P):=by
        intro s hs
        have hsI:s∈Icc (halfLeft P) (halfRight P):=⟨by unfold halfArcLength at huL;linarith [hs.1],hs.2⟩
        refine ⟨?_,hsI⟩
        have hdist:|s-halfProjection P t₀|≤ u:=by rw [show halfProjection P t₀=halfRight P from congrArg (halfProjection P) h.symm,abs_of_nonpos (sub_nonpos.mpr hs.2)];linarith [hs.1]
        exact (hFlat s hsI).trans_lt ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdist _) hC0.le).trans_lt
          (by rw [huN];field_simp [hC0.ne'];linarith))
      refine (show ENNReal.ofReal u≤ volume (Icc (halfRight P-u) (halfRight P)) by rw [Real.volume_Icc,show halfRight P-(halfRight P-u)=u by ring]).trans (measure_mono hSub)
  have hM:ENNReal.ofReal (u/halfArcLength P)≤ halfArcLaw P S:=by
    unfold halfArcLaw
    rw [Measure.map_apply (halfGraph_continuous P).measurable hS,halfArcInput_apply P _ ((halfGraph_continuous P).measurable hS)]
    rw [show u/halfArcLength P=(halfArcLength P)⁻¹*u by ring,ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
    exact mul_le_mul_right hLen _
  have hh:=ENNReal.toReal_mono (measure_ne_top _ _) hM
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  refine le_trans ?_ hh
  apply le_of_eq
  unfold c u
  rw [Real.div_rpow hr.le (by positivity),Real.rpow_neg (by positivity)]
  ring

def realBallFourierMoment {d:ℕ}(σ:Measure (EVec d))(p R:ℝ):ℝ:=
  ∫ξ in closedBall 0 R,‖fourierMeasure σ ξ‖^p

def actualFourierFlattening {d:ℕ}(σ:Measure (EVec d)):Prop:=
  ∀ε:ℝ,0< ε→∃p:ℝ,1≤ p ∧ ∃K:ℝ,0≤ K ∧ ∀R:ℝ,1≤ R→ realBallFourierMoment σ p R≤ K*R^ε

theorem realMoment_to_even {d:ℕ}(σ:Measure (EVec d))[IsProbabilityMeasure σ]
    {p:ℝ}{m:ℕ}(hmpos:0< m)(hm:p≤ 2*(m:ℝ))(hp:0≤ p){R:ℝ}(hR:0< R):
    ballFourierMoment σ (2*m) R≤ realBallFourierMoment σ p R :=by
  let ω:Measure (EVec d):=volume.restrict (closedBall 0 R)
  letI:IsFiniteMeasure ω:=⟨by unfold ω;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  have h1 ξ:‖fourierMeasure σ ξ‖≤ 1:=(norm_charFun_le _).trans_eq (by simp)
  have hI:Integrable (fun ξ=>‖fourierMeasure σ ξ‖^p) ω:=by
    apply (integrable_const (1:ℝ)).mono
    · have hf:Continuous (fourierMeasure σ):=continuous_charFun.comp (by fun_prop)
      exact (hf.norm.rpow_const (fun _=>Or.inr hp)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_one]
        exact Real.rpow_le_one (norm_nonneg _) (h1 ξ) hp
  apply integral_mono (fourierMoment_integrable ω σ (2*m)) hI
  intro ξ
  change ‖fourierMeasure σ ξ‖^(2*m)≤‖fourierMeasure σ ξ‖^p
  rw [←Real.rpow_natCast]
  by_cases h:‖fourierMeasure σ ξ‖=0
  · rw [h,Real.zero_rpow (show (↑(2*m):ℝ)≠0 by push_cast; positivity)] 
    exact Real.rpow_nonneg (by norm_num) _
  · apply Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)) (h1 ξ)
    push_cast
    exact hm

end
end R543.Actual
