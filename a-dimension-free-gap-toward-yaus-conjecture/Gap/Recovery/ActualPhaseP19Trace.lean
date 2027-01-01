module
public import Gap.Recovery.ActualPhaseP22Tail
public import Gap.Recovery.Section10.ActualRetainedMultiplier
public import Gap.Endpoint.WeakPositiveTrace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Extract simultaneously the two P19 traces needed by P23 from the
precise existing P18 marker. The heat constant is chosen before every
dimension, retained row, time and delta in (0,1]. -/
theorem actual_phase_P19_trace_uniform (L : NNReal) (j : ℕ) (hj : 2≤j)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K : ℝ} (hK : 0<K) :
    ∃ H≥0,∀ (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
      (p : ∀ k,RoundDensityBounds (I k).ρ) (Nmin : ℕ→ℕ) {J k : ℕ} {T α : ℝ}
      (hJ : j≤J) (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide : ∀ i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C : ℝ} {hδ : 0<δ} (hδ₁ : δ≤1) (S : ActualPhaseP18Data P δ C hδ)
      (i : ℕ) (hi : i∈P.indices) (t : ℝ) (ht : t∈Ioc 0 T),
      let n := (I k).dim
      let F := S.second.domain i t
      (∀ᵐ x ∂round n,roundH2Value F x∈Icc 0 1) ∧
      (∀ᵐ x ∂round n,positiveHeatPrimitive n t (fun y=>(I k).ρ y*(roundH2Value F y)^2/r.s k) x≤ENNReal.ofReal H) ∧
      (∀ᵐ x ∂round n,positiveHeatPrimitive n t (fun y=>‖roundH2Gradient F y‖^2) x≤ENNReal.ofReal H) := by
  obtain ⟨H,hH,hHeat⟩ := selected_retained_marker_heat_jets L j hj c hc hK
  refine ⟨4*H,by positivity,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide δ C hδ hδ₁ S i hi t ht n F
  have hW : S.second.W i t=ᵐ[weighted (I k).ρ] P.sec10w i t := (S.second.fields i hi).2.2.2.2.2.2.1 t
  obtain ⟨w,hw,hI,hFB,hCost⟩:=hHeat I r p Nmin hJ P Iwide i hi ht (S.second.W i t) hW hδ
  refine ⟨hFB,?_,(round_support n).mono fun x hx=>(hCost x hx).2.2.2.2.1⟩
  have hPsi := P.sec10Psi_measurable i t
  have hPsiB : ∀ᵐ y ∂round n,P.sec10Psi i t y∈Icc 0 1 := ae_of_all _ fun y=>activationEnlargement_between K _
  have hρ₀ : ∀ᵐ y ∂round n,0≤(I k).ρ y := (round_support n).mono fun y hy=>((I k).pair.2.2.2 y hy).1.le
  filter_upwards [round_support n] with x hx
  apply (marker_density_square_heat_bound (zero_lt_two.trans_le (I k).dim_ge) (I k).pair.1.continuous hρ₀
      hPsi.aestronglyMeasurable hPsiB (Lp.memLp (roundH2Value F)).aestronglyMeasurable hFB
      (r.scale_pos k) hx).trans
  have hV := (hCost x hx).2.2.2.2.2 1 (by norm_num)
  rw [one_mul,Real.one_rpow] at hV
  exact hV.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hH,hδ₁,mul_nonneg hH (sub_nonneg.mpr hδ₁)]))


theorem actual_phase_P19_trace_fixed (L : NNReal) (j : ℕ) (hj : 2≤j)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K : ℝ} (hK : 0<K) {δ : ℝ} (hδ : 0<δ) :
    ∃ H≥0,∀ (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
      (p : ∀ k,RoundDensityBounds (I k).ρ) (Nmin : ℕ→ℕ) {J k : ℕ} {T α : ℝ}
      (hJ : j≤J) (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide : ∀ i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {C : ℝ} (S : ActualPhaseP18Data P δ C hδ)
      (i : ℕ) (hi : i∈P.indices) (t : ℝ) (ht : t∈Ioc 0 T),
      let n := (I k).dim
      let F := S.second.domain i t
      (∀ᵐ x ∂round n,roundH2Value F x∈Icc 0 1) ∧
      (∀ᵐ x ∂round n,positiveHeatPrimitive n t (fun y=>(I k).ρ y*(roundH2Value F y)^2/r.s k) x≤ENNReal.ofReal H) ∧
      (∀ᵐ x ∂round n,positiveHeatPrimitive n t (fun y=>‖roundH2Gradient F y‖^2) x≤ENNReal.ofReal H) := by
  obtain ⟨H,hH,hHeat⟩ := selected_retained_marker_heat_jets L j hj c hc hK
  refine ⟨4*H+H*(1+δ),by positivity,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide C S i hi t ht n F
  have hW : S.second.W i t=ᵐ[weighted (I k).ρ] P.sec10w i t := (S.second.fields i hi).2.2.2.2.2.2.1 t
  obtain ⟨w,hw,hI,hFB,hCost⟩:=hHeat I r p Nmin hJ P Iwide i hi ht (S.second.W i t) hW hδ
  refine ⟨hFB,?_,(round_support n).mono fun x hx=>((hCost x hx).2.2.2.2.1).trans (ENNReal.ofReal_le_ofReal (by linarith only [mul_nonneg hH (show 0≤1+δ by positivity)]))⟩
  have hPsi := P.sec10Psi_measurable i t
  have hPsiB : ∀ᵐ y ∂round n,P.sec10Psi i t y∈Icc 0 1 := ae_of_all _ fun y=>activationEnlargement_between K _
  have hρ₀ : ∀ᵐ y ∂round n,0≤(I k).ρ y := (round_support n).mono fun y hy=>((I k).pair.2.2.2 y hy).1.le
  filter_upwards [round_support n] with x hx
  apply (marker_density_square_heat_bound (zero_lt_two.trans_le (I k).dim_ge) (I k).pair.1.continuous hρ₀
      hPsi.aestronglyMeasurable hPsiB (Lp.memLp (roundH2Value F)).aestronglyMeasurable hFB
      (r.scale_pos k) hx).trans
  have hV := (hCost x hx).2.2.2.2.2 1 (by norm_num)
  rw [one_mul,Real.one_rpow] at hV
  exact hV.trans (ENNReal.ofReal_le_ofReal (by linarith only [hH]))


end YauGap.Recovery
