module

public import Gap.Angular.MaskQuantitative
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.LiminfLimsup

open MeasureTheory Filter
open scoped ContDiff Topology

@[expose] public section

namespace YauGap.Endpoint

open YauGap.Selection YauGap.Geometry YauGap.Moving

/-- The two upper limits in (5.8), after exhausting all integer masks at
each input. The constant depends only on the fixed scalar cutoff. -/
theorem selected_dyadic_masks_limsup (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ i, RoundDensityBounds (I i).ρ) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) (hc : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) :
    let _ (i : ℕ) : IsProbabilityMeasure (weighted (I i).ρ) := (I i).pair.2.2.1.1
    let npos (i : ℕ) : 0 < (I i).dim := by have := (I i).dim_ge; omega
    let z i l := amplitudeMaskGraph hχ hsupp hj l (r.smooth i).2.1
    let q i l := actualAmplitudeResponse (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i) (z i l) l
    let err i l := (graphClipNorm (p i) (I i).pair (r.s i) (amplitudeScale l • q i l-z i l))^2
    let defc i l := (amplitudeScale l)^2*physicalGraphDefect (p i) (I i).pair (q i l) (q i l)
    (∀ i, Summable (err i) ∧ Summable (defc i)) ∧
      limsup (fun i ↦ ∑' l, err i l) atTop + limsup (fun i ↦ ∑' l, defc i l) atTop ≤
        ((74*65+(441+64)*(9/2))*5*(L : ℝ)^2/(Real.log 2)^2)/j := by
  let _ (i : ℕ) : IsProbabilityMeasure (weighted (I i).ρ) := (I i).pair.2.2.1.1
  let npos (i : ℕ) : 0 < (I i).dim := by have := (I i).dim_ge; omega
  let τ i := weighted (I i).ρ
  let z i l := amplitudeMaskGraph hχ hsupp hj l (r.smooth i).2.1
  let q i l := actualAmplitudeResponse (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i) (z i l) l
  let err i l := (graphClipNorm (p i) (I i).pair (r.s i) (amplitudeScale l • q i l-z i l))^2
  let defc i l := (amplitudeScale l)^2*physicalGraphDefect (p i) (I i).pair (q i l) (q i l)
  let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
  let E i := energy (τ i) (I i).A (r.a i)
  let V i := r.s i * roundGradSq (I i).dim (r.a i)
  let d i := defectFormValue (τ i) (I i).A (r.a i)
  let M i := massSq (τ i) (r.b i-r.a i)
  let DM i := (2*(4*(j : ℝ)+1)+3*D)*Real.sqrt (d i)*Real.sqrt (E i) + D*(E i+4)
  let DG i := 3*((4*(j : ℝ)+1)*Real.sqrt (M i)) + D*(V i+64)
  have hDM (i : ℕ) (S : Finset ℤ) : (∑ l ∈ S, err i l) ≤ 74*DG i+441*DM i ∧
      (∑ l ∈ S, defc i l) ≤ 64*DM i := by
    have h := smooth_dyadic_mask_response_budgets (I i).dim_ge (p i) (I i).pair (r.scale_pos i)
      hχ hL hsupp hc hj S (r.smooth i).2.1 (r.smooth i).2.2.1
      (fun x hx ↦ (r.chain i x hx).2.1) (r.centered i).2.1
    simpa only [r.unit_mass i,Real.sqrt_one,mul_one,show ((1:ℝ)+1)^2 = 4 by norm_num,
      err,defc,DG,DM,E,V,M,d,D] using h
  have hErr0 (i : ℕ) : 0 ≤ err i := fun _ ↦ sq_nonneg _
  have hDef0 (i : ℕ) : 0 ≤ defc i := fun l ↦
    mul_nonneg (sq_nonneg _) (physicalGraph_defect_nonneg (npos i) (p i) (I i).pair (q i l))
  change (∀ i, Summable (err i) ∧ Summable (defc i)) ∧
    limsup (fun i ↦ ∑' l, err i l) atTop + limsup (fun i ↦ ∑' l, defc i l) atTop ≤ _
  refine ⟨fun i ↦ ⟨summable_of_sum_le (hErr0 i) (fun S ↦ (hDM i S).1),
    summable_of_sum_le (hDef0 i) (fun S ↦ (hDM i S).2)⟩,?_⟩
  have hD0 : Tendsto d atTop (𝓝 0) := (selected_response_defects_tendsto I r).2.1
  have hEnergy (i : ℕ) : E i = d i + 1/2 := by
    have hPair := (I i).pair.2.2.1
    have hVar : variance (τ i) (r.a i) = 1 := by
      rw [hPair.variance_eq (r.smooth i).2.1.continuous,(r.centered i).2.1,r.unit_mass i]
      norm_num
    change energy (τ i) (I i).A (r.a i) = defectFormValue (τ i) (I i).A (r.a i) + 1/2
    rw [defectFormValue,hVar]
    ring
  have hE0 : Tendsto E atTop (𝓝 (1/2)) := by
    have hEq : E = fun i ↦ d i + 1/2 := funext hEnergy
    rw [hEq]
    simpa only [zero_add] using hD0.add (tendsto_const_nhds (x := (1/2 : ℝ)))
  have hV0 : Tendsto V atTop (𝓝 1) := selected_central_gradient_tendsto I r
  have hMflip (i : ℕ) : M i = massSq (τ i) (r.a i-r.b i) := by
    unfold M massSq
    apply integral_congr_ae
    exact ae_of_all _ (fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hM0 : Tendsto M atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r.difference
      (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun i ↦ (hMflip i).le.trans (le_add_of_nonneg_right ((I i).pair.2.2.1.energy_nonneg _)))
  have hDG : Tendsto DG atTop (𝓝 (D*65)) := by
    have h : Tendsto (fun i ↦ 3*((4*(j : ℝ)+1)*Real.sqrt (M i))+D*(V i+64))
        atTop (𝓝 (3*((4*(j : ℝ)+1)*Real.sqrt 0)+D*(1+64))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hM0.sqrt)).add
        (tendsto_const_nhds.mul (hV0.add tendsto_const_nhds))
    norm_num at h
    exact h
  have hDMlim : Tendsto DM atTop (𝓝 (D*(9/2))) := by
    have h : Tendsto (fun i ↦ (2*(4*(j : ℝ)+1)+3*D)*Real.sqrt (d i)*Real.sqrt (E i)+D*(E i+4))
        atTop (𝓝 ((2*(4*(j : ℝ)+1)+3*D)*Real.sqrt 0*Real.sqrt (1/2)+D*(1/2+4))) :=
      ((tendsto_const_nhds.mul hD0.sqrt).mul hE0.sqrt).add
        (tendsto_const_nhds.mul (hE0.add tendsto_const_nhds))
    convert h using 2
    rw [Real.sqrt_zero,mul_zero,zero_mul,zero_add]
    ring
  have hUpper₁ : Tendsto (fun i ↦ 74*DG i+441*DM i) atTop (𝓝 (74*(D*65)+441*(D*(9/2)))) :=
    (tendsto_const_nhds.mul hDG).add (tendsto_const_nhds.mul hDMlim)
  have hUpper₂ : Tendsto (fun i ↦ 64*DM i) atTop (𝓝 (64*(D*(9/2)))) :=
    tendsto_const_nhds.mul hDMlim
  have hLow₁ : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) (fun i ↦ ∑' l, err i l) :=
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun i ↦ tsum_nonneg (hErr0 i))).isCobounded_flip
  have hLow₂ : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) (fun i ↦ ∑' l, defc i l) :=
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun i ↦ tsum_nonneg (hDef0 i))).isCobounded_flip
  have h1 := limsup_le_limsup
    (Eventually.of_forall fun i ↦ Real.tsum_le_of_sum_le (hErr0 i) (fun S ↦ (hDM i S).1))
    hLow₁ hUpper₁.isBoundedUnder_le
  have h2 := limsup_le_limsup
    (Eventually.of_forall fun i ↦ Real.tsum_le_of_sum_le (hDef0 i) (fun S ↦ (hDM i S).2))
    hLow₂ hUpper₂.isBoundedUnder_le
  rw [hUpper₁.limsup_eq] at h1
  rw [hUpper₂.limsup_eq] at h2
  refine (add_le_add h1 h2).trans_eq ?_
  unfold D
  ring

end YauGap.Endpoint
