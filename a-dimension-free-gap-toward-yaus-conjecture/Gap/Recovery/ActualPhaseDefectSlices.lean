module
public import Gap.Recovery.ActualPhaseDefectFields
public import Gap.Recovery.ActualPhaseP19Trace
public import Gap.Endpoint.ExteriorTimeIntegral

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

def phaseDefectBaseUnscaled {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ : ℝ→ℝ)
    (z : PhaseProduct (I k).dim) : Amb (I k).dim :=
    phaseExceptionalValue ε D z • (deriv χ (phaseProductValue S z) • phaseProductGradient S z)+
      χ (phaseProductValue S z) • phaseExceptionalGradient ε D z

def phaseDefectForm {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ℓ : ℕ) (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ Φ ζ : ℝ→ℝ)
    (z : PhaseProduct (I k).dim) : Amb (I k).dim :=
  phaseCoefficientValue P ℓ Φ ζ z • phaseDefectBase S ε D χ z

def phaseDefectExterior {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ℓ : ℕ) (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ Φ ζ : ℝ→ℝ)
    (z : PhaseProduct (I k).dim) : TensorCoordinates (I k).dim :=
  amplitudeLevel z.2.1 • wedgeComponents (phaseCoefficientGradient P ℓ Φ ζ z)
    (phaseDefectBaseUnscaled S ε D χ z)

theorem phaseDefectBaseUnscaled_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {ε : ℝ} (hε : 0<ε) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ : ℝ→ℝ} (hχ : ContDiff ℝ 2 χ) : Measurable (phaseDefectBaseUnscaled S ε D χ) := by
  have hχd : Continuous (deriv χ) := (show ContDiff ℝ (1+1) χ from hχ).deriv'.continuous
  unfold phaseDefectBaseUnscaled
  exact ((phaseExceptionalValue_measurable hD).smul
    ((hχd.measurable.comp (phaseProductValue_measurable S)).smul (phaseProductGradient_measurable S))).add
      ((hχ.continuous.measurable.comp (phaseProductValue_measurable S)).smul
        (phaseExceptionalGradient_measurable (zero_lt_two.trans_le (I k).dim_ge) hε hD))

theorem phaseDefectForm_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ℓ : ℕ) {ε : ℝ} (hε : 0<ε) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ Φ ζ : ℝ→ℝ} (hχ : ContDiff ℝ 2 χ) (hΦ : Continuous Φ) (hζ : Continuous ζ) :
    Measurable (phaseDefectForm S ℓ ε D χ Φ ζ) :=
  (phaseCoefficientValue_measurable P ℓ hΦ hζ).smul (phaseDefectBase_measurable S hε hD hχ)

private theorem measurable_weighted_wedge {n : ℕ} {X : Type*} [MeasurableSpace X]
    {a : X→ℝ} {g b : X→Amb n} (ha : Measurable a) (hg : Measurable g) (hb : Measurable b) :
    Measurable (fun z=>a z • wedgeComponents (g z) (b z)) := by
  let W : ℝ×(Amb n×Amb n)→TensorCoordinates n := fun p=>p.1 • wedgeComponents p.2.1 p.2.2
  have hW : Continuous W := continuous_fst.smul (continuous_wedgeComponents.comp continuous_snd)
  exact hW.measurable.comp (ha.prodMk (hg.prodMk hb))

theorem phaseDefectExterior_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ℓ : ℕ) {ε : ℝ} (hε : 0<ε) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ Φ ζ : ℝ→ℝ} (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζ) :
    Measurable (phaseDefectExterior S ℓ ε D χ Φ ζ) := by
  unfold phaseDefectExterior
  apply measurable_weighted_wedge
  · exact (measurable_of_countable amplitudeLevel).comp measurable_snd.fst
  · exact phaseCoefficientGradient_measurable P ℓ hΦ hζ
  · exact phaseDefectBaseUnscaled_measurable S hε hD hχ

theorem phaseDefectUnscaled_slice {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ : ℝ→ℝ)
    (i : ℕ) (hi : i∈P.indices) (t : ℝ) :
    (fun x=>defectCutoffGradient χ (S.second.domain i t) (exceptionalHeat ε (D i) t) x)
      =ᵐ[round (I k).dim] fun x=>phaseDefectBaseUnscaled S ε D χ (x,i,t) := by
  filter_upwards [(phaseProduct_slice S i hi t).1,(phaseProduct_slice S i hi t).2] with x hx hy
  unfold defectCutoffGradient weakProfileGradient weakProfile phaseDefectBaseUnscaled phaseExceptionalValue phaseExceptionalGradient
  rw [hx,hy]

theorem phaseDefectExterior_zero {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ℓ : ℕ) (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) {χ Φ ζ : ℝ→ℝ} {a : ℝ}
    (hχ : ∀ x,0≤χ x) (hχ₀ : ∀ x≤a,χ x=0) (z : PhaseProduct (I k).dim)
    (hz : phaseProductValue S z≤a) : phaseDefectExterior S ℓ ε D χ Φ ζ z=0 := by
  have h₀ := hχ₀ _ hz
  have h₁ := nonnegative_cutoff_deriv_zero hχ h₀
  have hU : phaseDefectBaseUnscaled S ε D χ z=0 := by simp [phaseDefectBaseUnscaled,h₀,h₁]
  unfold phaseDefectExterior
  rw [hU]
  unfold wedgeComponents
  have hz : (innerSL ℝ (phaseCoefficientGradient P ℓ Φ ζ z)).smulRight
      (0:Amb (I k).dim)=0 := by ext1 x; simp
  rw [hz,map_zero,smul_zero]

private theorem exterior_const_smul {n : ℕ} {q : Form n} {d : Two n} (h : Exterior q d) (u : ℝ) :
    Exterior (u • q) (u • d) := by
  apply exterior_iff_mem_closedGraph.mpr
  exact (smoothExteriorGraph n).topologicalClosure.smul_mem u (exterior_iff_mem_closedGraph.mp h)

/-- Genuine fixed-order P24 slice, with the original amplitude factor
inserted in both graph components. This receiver does not assume the
slice norms or weaken the stationary coefficient fields. -/
theorem actual_phase_defect_slices_uniform (L : NNReal) (j : ℕ) (hj : 2≤j)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K : ℝ} (hK : 0<K)
    {δ : ℝ} (hδ : 0<δ) {a ε Kp : ℝ} (ha : 0<a) (hε : 0<ε) (hKp : 1≤Kp)
    (χ Φ ζ : ℝ→ℝ) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζ)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ) (hζc : HasCompactSupport ζ)
    (hχB : ∀ y,χ y∈Icc 0 1) (hχ₀ : ∀ y≤a,χ y=0)
    (hProf : ∀ y,|χ y|≤Kp ∧ |deriv χ y|≤Kp ∧ |Φ y|≤Kp ∧ |deriv Φ y|≤Kp ∧
      |ζ y|≤Kp ∧ |deriv ζ y|≤Kp)
    {ℓ : ℕ} (hℓ : 0<ℓ) :
    ∃ C₁≥0,∀ (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
      (p : ∀ k,RoundDensityBounds (I k).ρ) (Nmin : ℕ→ℕ) {J k : ℕ} {T α : ℝ}
      (hJ : j≤J) (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide : ∀ i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      (hZero : ∀ l≥P.O.N ℓ,P.O.up ℓ l=0 ∧ P.O.un ℓ l=0)
      {C : ℝ} (S : ActualPhaseP18Data P δ C hδ)
      (D : ℕ→Set (ℝ×Amb (I k).dim)) (hD : ∀ i,MeasurableSet (D i))
      (i : ℕ) (hi : i∈P.indices) (t : ℝ) (ht : t∈Ioc 0 T) (ht₁ : t≤1),
      let n := (I k).dim
      let F := S.second.domain i t
      let J := P.O.signedDomain ℓ i
      let H := P.O.tailDomain ℓ i
      let X := (r.s k/t^2)*(round n).real (exceptionalSection (D i) t)
      ∃ q : Form n, ∃ d : Two n,
        (q=ᵐ[round n] fun x=>phaseDefectForm S ℓ ε D χ Φ ζ (x,i,t)) ∧
        (d=ᵐ[round n] fun x=>phaseDefectExterior S ℓ ε D χ Φ ζ (x,i,t)) ∧
        Exterior q d ∧
        (r.s k/t)*‖q‖^2≤C₁*((amplitudeLevel i)^2*X) ∧
        intrinsic (I k).ρ (I k).A q≤C₁*((amplitudeLevel i)^2*
          (X+physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous (roundH2Gradient F))) ∧
        r.s k*‖d‖^2≤C₁*((amplitudeLevel i)^2*(X+r.s k*
          ((∫ x,‖wedgeComponents (roundH2Gradient J x) (roundH2Gradient F x)‖^2 ∂round n)+
            ∫ x,‖wedgeComponents (roundH2Gradient H x) (roundH2Gradient F x)‖^2 ∂round n))) := by
  obtain ⟨H₀,hH,hHeat⟩ := actual_phase_P19_trace_fixed L j hj c hc hK hδ
  obtain ⟨C₁,hC₁,hLocal⟩ := actual_defect_heat_slice ha hε
    (CommonOrderObstacleFamily.coefficientFixedBound_pos ℓ)
    (CommonOrderObstacleFamily.coefficientFixedLapBound_nonneg L ℓ)
    hH hH hKp χ Φ ζ hχ hΦ hζ hχc hΦc hζc hχB hχ₀ hProf
  refine ⟨C₁,hC₁,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide hZero C S D hD i hi t ht ht₁ n F J₀ H X
  let pair := (I k).pair
  let hn := zero_lt_two.trans_le (I k).dim_ge
  obtain ⟨hFB,hFmass,hFgrad⟩ := hHeat I r p Nmin hJ P Iwide S i hi t ht
  obtain ⟨hJB,hHB⟩ := P.O.coefficient_domain_bounds hℓ hZero i
  obtain ⟨q,d,hq,hd,hEx,hV,hA,hDcost⟩ := hLocal hn pair (r.scale_pos k) ht.1 ht₁
    (exceptionalSection (D i) t) (exceptionalSection_measurable (hD i) t) F J₀ H
    hFB (hJB.mono fun _ hx=>hx.1) (hHB.mono fun _ hx=>by rw [abs_of_nonneg hx.1.1];exact hx.1.2)
    (hJB.mono fun _ hx=>hx.2) (hHB.mono fun _ hx=>hx.2) hFmass hFgrad
  let M := amplitudeLevel i
  have hM : 0<M := amplitudeLevel_pos i
  have hpE : exceptionalHeat ε (D i) t=heatApply (Heat.kernel n) (ε*t)
    ((exceptionalSection (D i) t).indicator (fun _=>1)) := by
    funext x
    simp [exceptionalHeat,ht.1]
    rfl
  have hU := phaseDefectUnscaled_slice S ε D χ i hi t
  refine ⟨M • q,M • d,?_,?_,exterior_const_smul hEx M,?_,?_,?_⟩
  · filter_upwards [hq,Lp.coeFn_smul M q,hU] with x he hm hu
    rw [hm,Pi.smul_apply,he,← hpE,hu]
    change M • ((weakProfile J₀ Φ x*weakProfile H ζ x) • phaseDefectBaseUnscaled S ε D χ (x,i,t)) =
      (weakProfile J₀ Φ x*weakProfile H ζ x) • (M • phaseDefectBaseUnscaled S ε D χ (x,i,t))
    rw [smul_smul,smul_smul,mul_comm M]
  · filter_upwards [hd,Lp.coeFn_smul M d,hU] with x he hm hu
    rw [hm,Pi.smul_apply,he,← hpE,hu]
    rfl
  · rw [norm_smul,Real.norm_of_nonneg hM.le,mul_pow]
    calc
      _ = M^2*((r.s k/t)*‖q‖^2) := by ring
      _ ≤ M^2*(C₁*X) := mul_le_mul_of_nonneg_left hV (sq_nonneg _)
      _ = _ := by ring
  · have hE : intrinsic (I k).ρ (I k).A (⇑(M • q : Form n)) =
        M^2*intrinsic (I k).ρ (I k).A q := by
      unfold intrinsic
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(withDensity_absolutelyContinuous _ _) (Lp.coeFn_smul M q)] with x hx
      rw [hx,Pi.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [hE]
    have hEF : physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
        (roundH2Gradient F)=∫ x,⟪(I k).A x (roundH2Gradient F x),roundH2Gradient F x⟫_ℝ ∂weighted (I k).ρ := by
      rw [physicalJetEnergy_eq_integral,weighted_integral_eq_mul (I k).pair]
    rw [hEF]
    exact (mul_le_mul_of_nonneg_left hA (sq_nonneg M)).trans_eq (by ring)
  · rw [norm_smul,Real.norm_of_nonneg hM.le,mul_pow]
    calc
      _ = M^2*(r.s k*‖d‖^2) := by ring
      _ ≤ M^2*(C₁*(X+r.s k*((∫ x,‖wedgeComponents (roundH2Gradient J₀ x) (roundH2Gradient F x)‖^2 ∂round n)+
          ∫ x,‖wedgeComponents (roundH2Gradient H x) (roundH2Gradient F x)‖^2 ∂round n))) :=
        mul_le_mul_of_nonneg_left hDcost (sq_nonneg _)
      _ = _ := by ring

end YauGap.Recovery
