module
public import Gap.Recovery.ActualPhaseDefectScalar
public import Gap.Recovery.ActualPhaseP19Trace
public import Gap.Recovery.ActualPhaseDefectCostFields

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000

/-- The actual (P23) scalar test carries small mass (O(t) times the
original exceptional-center cost) and finite round square mass. The
heat primitive controls density without a dimension-dependent bound. -/
theorem actual_phase_scalar_slice_costs (L : NNReal) (j : ℕ) (hj : 2≤j)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K : ℝ} (hK : 0<K)
    {δ : ℝ} (hδ : 0<δ) {a ε Kp : ℝ} (ha : 0<a) (hε : 0<ε) (hKp : 0≤Kp)
    (χ Φ : ℝ→ℝ) (hχ : Continuous χ) (hΦ : Continuous Φ)
    (hχB : ∀ y,χ y∈Icc 0 1) (hχ₀ : ∀ y≤a,χ y=0) (hΦB : ∀ y,|Φ y|≤Kp) :
    ∃ C₁≥0,∀ (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
      (p : ∀ k,RoundDensityBounds (I k).ρ) (Nmin : ℕ→ℕ) {J k : ℕ} {T α : ℝ}
      (hJ : j≤J) (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide : ∀ i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {C : ℝ} (S : ActualPhaseP18Data P δ C hδ)
      (D : ℕ→Set (ℝ×Amb (I k).dim)) (hD : ∀ i,MeasurableSet (D i))
      (i : ℕ) (hi : i∈P.indices) (t : ℝ) (ht : t∈Ioc 0 T),
      let n := (I k).dim
      let q (x : Amb n) := phaseDefectScalar S ε D χ Φ (x,i,t)
      let X := phaseCenterAreaCost (r.s k) D i t
      Integrable (fun x=>‖q x‖^2) (round n) ∧
      Integrable (fun x=>‖q x‖^2) (weighted (I k).ρ) ∧
      (∫ x,‖q x‖^2 ∂round n)≤(C₁*t^2/r.s k)*((amplitudeLevel i)^2*X) ∧
      (∫ x,‖q x‖^2 ∂weighted (I k).ρ)≤(C₁*t)*((amplitudeLevel i)^2*X) := by
  obtain ⟨H,hH,hP19⟩ := actual_phase_P19_trace_fixed L j hj c hc hK hδ
  let Ae := 1+2/ε+4/ε^2
  let β := 1-Real.exp (-1)
  let C₀ := (a^2)⁻¹*H/β
  let C₁ := Kp^2*Ae*(1+C₀)
  have hAe : 0≤Ae := by unfold Ae; positivity
  have hβ : 0<β := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hC₀ : 0≤C₀ := by unfold C₀; positivity
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  refine ⟨C₁,hC₁,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide C S D hD i hi t ht n q X
  let _ : IsProbabilityMeasure (weighted (I k).ρ) := (I k).pair.2.2.1.1
  let μ := round n
  let τ := weighted (I k).ρ
  let s := r.s k
  let g := exceptionalHeat ε (D i) t
  let F := S.second.domain i t
  let m := amplitudeLevel i
  have hm : 0<m := amplitudeLevel_pos i
  have hn : 0<n := zero_lt_two.trans_le (I k).dim_ge
  have hs : 0<s := r.scale_pos k
  have hX : 0≤X := phaseCenterAreaCost_nonneg hs.le D i t
  have hg := exceptionalHeat_smooth hn hε (hD i) t
  have hgB : ∀ᵐ x ∂μ,g x∈Icc 0 1 := (round_support n).mono fun _ hx=>exceptionalHeat_bound hn hε (hD i) t hx
  obtain ⟨hFB,hHeat,_⟩ := hP19 I r p Nmin hJ P Iwide S i hi t ht
  have hBudget := exceptionalHeat_scaled_budget hn hε (hD i) ht.1 hs.le
  change (s/t)*roundScalarHeatCost t g+s*roundFieldCost n t (gradS g)≤Ae*X at hBudget
  have hField₀ : 0≤roundFieldCost n t (gradS g) :=
    integral_nonneg fun _=>add_nonneg (mul_nonneg (inv_nonneg.mpr ht.1.le) (sq_nonneg _)) (sq_nonneg _)
  have hV := (le_add_of_nonneg_right (mul_nonneg hs.le hField₀)).trans hBudget
  have hV' : s*roundScalarHeatCost t g≤t*(Ae*X) := by
    have he := mul_le_mul_of_nonneg_left hV ht.1.le
    calc
      _ = t*((s/t)*roundScalarHeatCost t g) := by field_simp [ht.1.ne']
      _ ≤ _ := he
  have hScalarR : (∫ x,(g x)^2 ∂μ)≤(t^2/s)*(Ae*X) := by
    have hgR : (∫ x,(g x)^2 ∂μ)≤t*roundScalarHeatCost t g := by
      unfold roundScalarHeatCost
      have h₀ := mul_nonneg ht.1.le (integral_nonneg (μ:=μ) fun x=>sq_nonneg ‖gradS g x‖)
      rw [mul_add,← mul_assoc,mul_inv_cancel₀ ht.1.ne',one_mul]
      linarith only [h₀]
    calc
      _ ≤ t*roundScalarHeatCost t g := hgR
      _ = (t/s)*(s*roundScalarHeatCost t g) := by field_simp [hs.ne']
      _ ≤ (t/s)*(t*(Ae*X)) := mul_le_mul_of_nonneg_left hV' (div_nonneg ht.1.le hs.le)
      _ = _ := by ring
  have hScalarW := actual_phase_scalar_mass_trace hn (I k).pair hg ha hs ht.1 hH F hFB hχ hχB hχ₀ hHeat
  change (∫ x,(weakProfile F χ x)^2*(g x)^2 ∂τ)≤C₀*(s*roundScalarHeatCost t g) at hScalarW
  have hScalarW' := hScalarW.trans (mul_le_mul_of_nonneg_left hV' hC₀)
  have hqm : Measurable q := (phaseDefectScalar_measurable S ε hD hχ hΦ).comp
    (measurable_id.prodMk measurable_const)
  have hb : ∀ᵐ x ∂μ,‖q x‖^2≤m^2*Kp^2*(g x)^2 := ae_of_all _ fun x=>by
    change |m*Φ (phaseResponseArgument (r:=r) (k:=k) (x,i,t))*χ (phaseProductValue S (x,i,t))*g x|^2≤_
    rw [sq_abs,mul_pow,mul_pow,mul_pow]
    have hΦ₂ := pow_le_pow_left₀ (abs_nonneg _) (hΦB (phaseResponseArgument (r:=r) (k:=k) (x,i,t))) 2
    rw [sq_abs] at hΦ₂
    have hχ₂ := pow_le_one₀ (hχB (phaseProductValue S (x,i,t))).1 (hχB (phaseProductValue S (x,i,t))).2 (n:=2)
    calc
      _ ≤ m^2*Kp^2*(χ (phaseProductValue S (x,i,t)))^2*(g x)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΦ₂ (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ₂ (mul_nonneg (sq_nonneg m) (sq_nonneg Kp))) (sq_nonneg (g x))]
  have hAC : τ≪μ := withDensity_absolutelyContinuous _ _
  have hgIμ : Integrable (fun x=>(g x)^2) μ := (isotropic_round_stress hn).integrable (hg.continuous.pow 2)
  have hgIτ : Integrable (fun x=>(g x)^2) τ := (I k).pair.2.2.1.integrable (hg.continuous.pow 2)
  have hIμ := (hgIμ.const_mul (m^2*Kp^2)).mono' (hqm.norm.pow_const 2).aestronglyMeasurable
    (hb.mono fun x hx=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hx)
  have hbt : ∀ᵐ x ∂τ,‖q x‖^2≤m^2*Kp^2*(g x)^2 := hAC.ae_le hb
  have hIτ := (hgIτ.const_mul (m^2*Kp^2)).mono' (hqm.norm.pow_const 2).aestronglyMeasurable
    (hbt.mono fun x hx=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hx)
  have hWb : ∀ᵐ x ∂τ,‖q x‖^2≤m^2*Kp^2*((weakProfile F χ x)^2*(g x)^2) := by
    filter_upwards [hAC.ae_le ((phaseProduct_slice S i hi t).1)] with x hx
    change |m*Φ (phaseResponseArgument (r:=r) (k:=k) (x,i,t))*χ (phaseProductValue S (x,i,t))*g x|^2≤_
    rw [sq_abs,mul_pow,mul_pow,mul_pow,← hx]
    have hΦ₂ := pow_le_pow_left₀ (abs_nonneg _) (hΦB (phaseResponseArgument (r:=r) (k:=k) (x,i,t))) 2
    rw [sq_abs] at hΦ₂
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΦ₂ (sq_nonneg m)) (sq_nonneg _)) (sq_nonneg _)).trans_eq (by unfold weakProfile;ring)
  have hProfileMeas : AEStronglyMeasurable (weakProfile F χ) τ :=
    hχ.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable (roundH2Value F)).mono_ac hAC)
  have hpI : Integrable (fun x=>(weakProfile F χ x)^2*(g x)^2) τ :=
    hgIτ.bdd_mul (hProfileMeas.pow 2) (c:=1) (ae_of_all _ fun x=>by
      change ‖(χ (roundH2Value F x))^2‖≤1
      rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_one₀ (hχB _).1 (hχB _).2)
  refine ⟨hIμ,hIτ,?_,?_⟩
  · calc
      _ ≤ m^2*Kp^2*(∫ x,(g x)^2 ∂μ) := by rw [← integral_const_mul];exact integral_mono_ae hIμ (hgIμ.const_mul _) hb
      _ ≤ m^2*Kp^2*((t^2/s)*(Ae*X)) := mul_le_mul_of_nonneg_left hScalarR (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ((Kp^2*Ae)*t^2/s)*(m^2*X) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) hX)
        apply div_le_div_of_nonneg_right _ hs.le
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold C₁
        exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hAe) (by linarith)
  · calc
      _ ≤ m^2*Kp^2*(∫ x,(weakProfile F χ x)^2*(g x)^2 ∂τ) := by
        rw [← integral_const_mul]; exact integral_mono_ae hIτ (hpI.const_mul _) hWb
      _ ≤ m^2*Kp^2*(C₀*(t*(Ae*X))) := mul_le_mul_of_nonneg_left hScalarW' (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ((Kp^2*Ae*C₀)*t)*(m^2*X) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) hX)
        apply mul_le_mul_of_nonneg_right _ ht.1.le
        unfold C₁
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg _) hAe)

end YauGap.Recovery
