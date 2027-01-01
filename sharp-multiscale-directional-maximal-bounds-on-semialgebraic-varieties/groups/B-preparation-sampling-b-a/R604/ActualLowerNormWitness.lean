module
public import R604.ActualLowerProjectiveTest
public import R604.ActualHilbertFiniteBounds
public import R604.ActualLineFiniteBounds

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem memLp_of_finite_power {X:Type*} [MeasurableSpace X] {μ:Measure X}
    {f:X→ℂ} (hf:Measurable f) {p:ℝ} (hp:0<p)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ)≠⊤):
    MemLp f (ENNReal.ofReal p) μ:=by
  apply (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)).mpr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hi:(∫⁻x,‖f x‖ₑ^p ∂μ)=∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ:=by
    apply lintegral_congr
    intro x
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hi]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hFin

theorem eLpNorm_ofReal_power {X:Type*} [MeasurableSpace X] {μ:Measure X}
    {f:X→ℂ} (hf:AEStronglyMeasurable f μ) {p:ℝ} (hp:0<p):
    eLpNorm f (ENNReal.ofReal p) μ =
      (∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ)^(1/p:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem eLpNorm_ENNReal_lower {X:Type*} [MeasurableSpace X] {μ:Measure X}
    {f:X→ℝ≥0∞} (hf:AEMeasurable f μ) {E:Set X} (hE:MeasurableSet E)
    {p:ℝ} (hp:0<p) {a:ℝ≥0∞} (ha:∀x∈E,a≤f x):
    a*(μ E)^(1/p:ℝ)≤eLpNorm f (ENNReal.ofReal p) μ:=by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hM:a^p*μ E≤∫⁻x,‖f x‖ₑ^p ∂μ:=by
    have he:(∫⁻x in E,a^p ∂μ)=a^p*μ E:=by rw [lintegral_const,Measure.restrict_apply_univ]
    rw [←he,←lintegral_indicator hE]
    apply lintegral_mono
    intro x
    by_cases hx:x∈E
    · rw [indicator_of_mem hx]
      change a^p≤(f x)^p
      exact ENNReal.rpow_le_rpow (ha x hx) hp.le
    · rw [indicator_of_notMem hx]
      exact zero_le
  have H:=ENNReal.rpow_le_rpow hM (by positivity:0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  exact H

theorem lineMaximal_zero_input (n:ℕ) (V:Finset (Ambient (n+1))):
    lineMaximal V (0:Ambient (n+1)→ℂ)=0:=by funext x;simp [lineMaximal,lineAverage]

theorem lineMaximal_ae_zero (n:ℕ) (V:Finset (Ambient (n+1)))
    (f:Ambient (n+1)→ℂ) (hf:f =ᵐ[volume] (0:Ambient (n+1)→ℂ)) :
    lineMaximal V f =ᵐ[volume] 0:=by
  classical
  have h:∀v∈V,lineMaximal {v} f =ᵐ[volume] 0:=by
    intro v hv
    by_cases hz:v=0
    · subst v
      filter_upwards [hf] with x hx
      rw [lineMaximal_zero_singleton,hx,Pi.zero_apply,norm_zero,ENNReal.ofReal_zero,Pi.zero_apply]
    · let u:Ambient (n+1):=‖v‖⁻¹ • v
      have hN:0<‖v‖:=norm_pos_iff.mpr hz
      have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
      have hEq:lineMaximal {v} f=lineMaximal {u} f:=funext fun x=>(lineMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero hN.ne') f x).symm
      rw [hEq,←lineMaximal_zero_input n {u}]
      exact line_unit_maximal_ae_eq n hu hf
  have hAll:∀ᵐx:Ambient (n+1) ∂volume,∀v∈V,lineMaximal {v} f x=0:=
    (ae_ball_iff V.finite_toSet.countable).mpr (fun v hv=>h v hv)
  filter_upwards [hAll] with x hx
  rw [lineMaximal_eq_biSup]
  exact le_antisymm (iSup_le fun v=>iSup_le fun hv=>(hx v hv).le) zero_le

/-- The small-ball/cube proof yields norm-level estimates for any positive p.
The same actual input serves both physical operators, and no output
upper estimate is used to infer this lower bound. -/
theorem actual_projective_normWitness (n k m:ℕ) (hm:0<m) (Z:Set (Ambient (n+1)))
    (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z k) {p:ℝ} (hp:0<p):
    ∃ (V:Finset (Ambient (n+1))) (J:ℕ) (A:ℝ≥0∞),
      let δ:=1/(10*(m:ℝ))
      (V:Set (Ambient (n+1)))⊆Z ∧ V.card=J ∧ J≤m^k ∧ m^k≤(n+1)*J ∧
      0<A ∧ A≠⊤ ∧
      (ENNReal.ofReal (δ/3)*(A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k)^(1/p:ℝ)) /
        (((2:ℝ≥0∞)^(n+1)*A*ENNReal.ofReal (6*δ)^(k+1))^(1/p:ℝ)) ≤
        strongOperatorNorm (ENNReal.ofReal p) (lineMaximal V) ∧
      (ENNReal.ofReal ((2*δ)/(3*Real.pi))*(A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k)^(1/p:ℝ)) /
        (((2:ℝ≥0∞)^(n+1)*A*ENNReal.ofReal (6*δ)^(k+1))^(1/p:ℝ)) ≤
        strongOperatorNorm (ENNReal.ofReal p) (lineHilbertMaximal V) ∧
      (ENNReal.ofReal (δ/6)*(A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k)) /
        ((2:ℝ≥0∞)^(n+1)*A*ENNReal.ofReal (6*δ)^(k+1)) ≤
        weakOneOperatorNorm (lineMaximal V) ∧
      (ENNReal.ofReal (δ/(3*Real.pi))*(A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k)) /
        ((2:ℝ≥0∞)^(n+1)*A*ENNReal.ofReal (6*δ)^(k+1)) ≤
        weakOneOperatorNorm (lineHilbertMaximal V) := by
  obtain ⟨V,f,E,J,A,hV,hJ,hJm,hCount,hA,hAf,hf,hE,hVol,hMass,hOut⟩:=
    actual_projective_smalltest hm Z hRep hDim
  let δ:ℝ:=1/(10*(m:ℝ))
  let C:ℝ≥0∞:=(2:ℝ≥0∞)^(n+1)*A*ENNReal.ofReal (6*δ)^(k+1)
  let B:ℝ≥0∞:=A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k
  have hδ:0<δ:=by positivity
  have hJpos:0<J:=by
    by_contra! hZ
    rw [Nat.le_zero.mp hZ,mul_zero] at hCount
    exact (not_le_of_gt (pow_pos hm _)) hCount
  have hB:0<B:=by
    unfold B
    exact ENNReal.mul_pos (mul_ne_zero hA.ne' (by exact_mod_cast hJpos.ne')) (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hCf:C≠⊤:=by
    unfold C
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hAf) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hF(q:ℝ)(hq:0<q):(∫⁻x,ENNReal.ofReal (‖f x‖^q) ∂volume)≠⊤:=
    ne_top_of_le_ne_top hCf (hMass q hq)
  have hLp(q:ℝ)(hq:0<q):MemLp f (ENNReal.ofReal q) volume:=memLp_of_finite_power hf hq (hF q hq)
  have hL2:MemLp f 2 volume:=by simpa using hLp 2 (by norm_num)
  have hF2:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤:=by simpa only [Real.rpow_two] using hF 2 (by norm_num)
  have hPos:=line_finite_strong_two n V f hf.aestronglyMeasurable hF2
  have hV0:∀v∈V,v≠0:=by
    intro v hv h0
    obtain ⟨i,hi,_,_⟩:=hRep v (hV hv)
    simp [h0] at hi
  have hHil:=lineHilbert_finite_strong_two n V hV0 f hf.aestronglyMeasurable hF2
  have hNot:¬ (f =ᵐ[volume] (0:Ambient (n+1)→ℂ)) := by
    intro hf0
    have hAE:∀ᵐx∂volume,lineMaximal V f x=0:=lineMaximal_ae_zero n V f hf0
    have hNull:volume {x|lineMaximal V f x≠0}=0:=ae_iff.mp hAE
    have hSub:E⊆{x|lineMaximal V f x≠0}:=by
      intro x hx
      change lineMaximal V f x≠0
      intro hz
      have H:ENNReal.ofReal (δ/3)≤lineMaximal V f x:=(hOut x hx).1
      rw [hz] at H
      exact not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity:0<δ/3)) H
    have hE0:volume E=0:=measure_mono_null hSub hNull
    exact hB.ne' (hVol.symm.trans hE0)
  have hN(q:ℝ)(hq:0<q):eLpNorm f (ENNReal.ofReal q) volume≠0:=
    fun H=>hNot ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq).ne').mp H)
  have hUpper(q:ℝ)(hq:0<q):eLpNorm f (ENNReal.ofReal q) volume≤C^(1/q:ℝ):=by
    rw [eLpNorm_ofReal_power hf.aestronglyMeasurable hq]
    exact ENNReal.rpow_le_rpow (hMass q hq) (by positivity)
  have hN1:eLpNorm f 1 volume≠0:=by simpa using hN 1 zero_lt_one
  have hU1:eLpNorm f 1 volume≤C:=by simpa using hUpper 1 zero_lt_one
  have hL1:MemLp f 1 volume:=by simpa using hLp 1 zero_lt_one
  refine ⟨V,J,A,hV,hJ,hJm,hCount,hA,hAf,?_,?_,?_,?_⟩
  · have H:=eLpNorm_ENNReal_lower hPos.1 hE hp (fun x hx=>(hOut x hx).1)
    rw [hVol] at H
    apply (ENNReal.div_le_div H (hUpper p hp)).trans
    unfold strongOperatorNorm
    exact le_iSup_of_le f (le_iSup_of_le (hLp p hp) (le_iSup_of_le (hN p hp) le_rfl))
  · have H:=eLpNorm_ENNReal_lower hHil.1 hE hp (fun x hx=>(hOut x hx).2)
    rw [hVol] at H
    apply (ENNReal.div_le_div H (hUpper p hp)).trans
    unfold strongOperatorNorm
    exact le_iSup_of_le f (le_iSup_of_le (hLp p hp) (le_iSup_of_le (hN p hp) le_rfl))
  · have hSub:E⊆{x|ENNReal.ofReal (δ/6)<lineMaximal V f x}:=by
      intro x hx
      change ENNReal.ofReal (δ/6)<lineMaximal V f x
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity:0<δ/3)).mpr (by linarith)) (hOut x hx).1
    have he:ENNReal.ofReal (δ/6)*volume E≤weakOneSeminorm (lineMaximal V f):=
      (mul_le_mul' le_rfl (measure_mono hSub)).trans
        (le_iSup_of_le (δ/6) (le_iSup_of_le (by positivity:0<δ/6) le_rfl))
    rw [hVol] at he
    apply (ENNReal.div_le_div he hU1).trans
    unfold weakOneOperatorNorm
    exact le_iSup_of_le f (le_iSup_of_le hL1 (le_iSup_of_le hN1 le_rfl))
  · have hSub:E⊆{x|ENNReal.ofReal (δ/(3*Real.pi))<lineHilbertMaximal V f x}:=by
      intro x hx
      change ENNReal.ofReal (δ/(3*Real.pi))<lineHilbertMaximal V f x
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity:0<(2*δ)/(3*Real.pi))).mpr ?_) (hOut x hx).2
      exact (div_lt_div_iff_of_pos_right (by positivity:0<3*Real.pi)).mpr (by linarith)
    have he:ENNReal.ofReal (δ/(3*Real.pi))*volume E≤weakOneSeminorm (lineHilbertMaximal V f):=
      (mul_le_mul' le_rfl (measure_mono hSub)).trans
        (le_iSup_of_le (δ/(3*Real.pi)) (le_iSup_of_le (by positivity:0<δ/(3*Real.pi)) le_rfl))
    rw [hVol] at he
    apply (ENNReal.div_le_div he hU1).trans
    unfold weakOneOperatorNorm
    exact le_iSup_of_le f (le_iSup_of_le hL1 (le_iSup_of_le hN1 le_rfl))

end
end R604
