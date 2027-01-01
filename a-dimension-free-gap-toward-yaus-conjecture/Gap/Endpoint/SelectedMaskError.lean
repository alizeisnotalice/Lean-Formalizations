module

public import Gap.Endpoint.BaseMaskFamily
public import Gap.Angular.SelectedMaskLimit

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem graphClipNorm_controls_mass (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 ≤ s) (x : RoundDomain n) :
    ‖weightedH2Value p x‖^2 ≤ (graphClipNorm p h s x)^2 := by
  let _ := h.2.2.1.1
  have hE := (div_nonneg (sq_nonneg _) (by norm_num)).trans (weighted_graph_half hn h p x)
  unfold graphClipNorm
  rw [Real.sq_sqrt (graphClipForm_nonneg hn p h hs x),graphClipForm_apply,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  linarith only [hE,mul_nonneg hs (sq_nonneg ‖roundH2Gradient x‖)]

theorem physicalGraphDefect_eq_graphDefectPair (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)] (x : RoundDomain n) :
    physicalGraphDefect p h x x = graphDefectPair p h.2.1.continuous x x := by
  rw [physicalGraphDefect_eq_centered,graphDefectPair,real_inner_self_eq_norm_sq]
  rfl

/-- Constant in the complete (C:8) mask estimate. It only uses the
Lipschitz constant of the frozen scale cutoff. -/
def baseMaskErrorConstant (L : NNReal) : ℝ :=
  (74*65+(441+64)*(9/2))*5*(L : ℝ)^2/(Real.log 2)^2

/-- Fixed-order full mask estimate with its actual dimension-free
1/j error. A single choice of parameters can use this at every
order independently of the phase or coefficient tested later. -/
theorem selected_full_mask_error_at_order (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ i, RoundDensityBounds (I i).ρ)
    {j : ℕ} (hj : 0 < j) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {η : ℝ} (hLimit : baseMaskErrorConstant L / j < η) :
    ∀ᶠ k in atTop,
      let h := (I k).pair
      let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
      let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
      let z i := baseMaskGraph (r.smooth k).2.1 hj i
      let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
        (retainedMaskLabel i)
      ∀ R : Finset ℕ, (∑ i ∈ R, (graphClipNorm (p k) h (r.s k) (amplitudeLevel i • q i-z i))^2) +
        (∑ i ∈ R, (amplitudeLevel i)^2 * graphDefectPair (p k) h.2.1.continuous (q i) (q i)) ≤ η := by
  let C := baseMaskErrorConstant L
  let τ k := weighted (I k).ρ
  let E k := energy (τ k) (I k).A (r.a k)
  let V k := r.s k * roundGradSq (I k).dim (r.a k)
  let A k := defectFormValue (τ k) (I k).A (r.a k)
  let M k := massSq (τ k) (r.b k-r.a k)
  let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
  let bM e a := (2*(4*(j : ℝ)+1)+3*D)*Real.sqrt a*Real.sqrt e+D*(e+4)
  let bG v m := 3*((4*(j : ℝ)+1)*Real.sqrt m)+D*(v+64)
  have hA : Tendsto A atTop (𝓝 0) := (selected_response_defects_tendsto I r).2.1
  have hE : Tendsto E atTop (𝓝 (1/2)) := by
    have he (k : ℕ) : E k = A k + 1/2 := by
      have hVar : variance (τ k) (r.a k) = 1 := by
        rw [(I k).pair.2.2.1.variance_eq (r.smooth k).2.1.continuous,
          (r.centered k).2.1,r.unit_mass k]
        norm_num
      change E k = E k - (1/2)*variance (τ k) (r.a k)+1/2
      rw [hVar]
      ring
    rw [show E = fun k => A k+1/2 from funext he]
    simpa only [zero_add] using hA.add (tendsto_const_nhds (x := (1/2:ℝ)))
  have hV : Tendsto V atTop (𝓝 1) := selected_central_gradient_tendsto I r
  have hM : Tendsto M atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => by
      have hflip : M k = massSq (τ k) (r.a k-r.b k) := by
        unfold M massSq
        exact integral_congr_ae (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
      rw [hflip]
      exact le_add_of_nonneg_right ((I k).pair.2.2.1.energy_nonneg _)) r.difference
  have hbM : Tendsto (fun k => bM (E k) (A k)) atTop (𝓝 (D*(9/2))) := by
    have ht : Tendsto (fun k => bM (E k) (A k)) atTop (𝓝 (bM (1/2) 0)) :=
      ((tendsto_const_nhds.mul hA.sqrt).mul hE.sqrt).add
        (tendsto_const_nhds.mul (hE.add tendsto_const_nhds))
    have heq : bM (1/2) 0 = D*(9/2) := by
      unfold bM
      rw [Real.sqrt_zero,mul_zero,zero_mul,zero_add]
      ring
    rwa [heq] at ht
  have hbG : Tendsto (fun k => bG (V k) (M k)) atTop (𝓝 (D*65)) := by
    have ht : Tendsto (fun k => bG (V k) (M k)) atTop (𝓝 (bG 1 0)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hM.sqrt)).add
        (tendsto_const_nhds.mul (hV.add tendsto_const_nhds))
    simpa [bG,show (1:ℝ)+64=65 by norm_num] using ht
  have hBoth : Tendsto (fun k => 74*bG (V k) (M k)+505*bM (E k) (A k))
      atTop (𝓝 (C/j)) := by
    convert (hbG.const_mul 74).add (hbM.const_mul 505) using 2
    unfold C baseMaskErrorConstant D
    ring
  filter_upwards [hBoth.eventually_lt_const hLimit] with k hk
  dsimp only
  let h := (I k).pair
  let _ := h.2.2.1.1
  let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
  let z l := amplitudeMaskGraph dyadicAmplitudeCutoff_smooth
    (fun _ => dyadicAmplitudeCutoff_zero) hj l (r.smooth k).2.1
  let q l := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z l) l
  intro R
  have hRaw := smooth_dyadic_mask_response_budgets (I k).dim_ge (p k) h (r.scale_pos k)
    dyadicAmplitudeCutoff_smooth hL (fun _ => dyadicAmplitudeCutoff_zero)
    (fun x => abs_le.mpr ⟨by linarith only [(dyadicAmplitudeCutoff_mem_Icc x).1],
      (dyadicAmplitudeCutoff_mem_Icc x).2⟩) hj (R.map retainedMaskLabel)
    (r.smooth k).2.1 (r.smooth k).2.2.1 (fun x hx => (r.chain k x hx).2.1) (r.centered k).2.1
  change (∑ i ∈ R, (graphClipNorm (p k) h (r.s k) (amplitudeLevel i • q (retainedMaskLabel i)-
    z (retainedMaskLabel i)))^2) +
    (∑ i ∈ R, (amplitudeLevel i)^2 * graphDefectPair (p k) h.2.1.continuous
      (q (retainedMaskLabel i)) (q (retainedMaskLabel i))) ≤ η
  simp only [r.unit_mass k,Real.sqrt_one,mul_one,show ((1:ℝ)+1)^2=4 by norm_num,
    Finset.sum_map,physicalGraphDefect_eq_graphDefectPair] at hRaw
  have hEq (i : ℕ) : amplitudeScale (retainedMaskLabel i) = amplitudeLevel i :=
    amplitudeScale_sub_one_eq_level i
  simp only [hEq] at hRaw
  obtain ⟨hErr,hDef⟩ := hRaw
  change (∑ i ∈ R, (graphClipNorm (p k) h (r.s k)
    (amplitudeLevel i • q (retainedMaskLabel i)-z (retainedMaskLabel i)))^2) ≤
      74*bG (V k) (M k)+441*bM (E k) (A k) at hErr
  change _ ≤ 64*bM (E k) (A k) at hDef
  linarith only [hErr,hDef,hk]

/-- Any prescribed base-mask error tolerance is obtained by first fixing
the mask order and then taking sufficiently late physical inputs. This
controls every retained finite sublist at those inputs. -/
theorem selected_full_mask_error_eventually (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ i, RoundDensityBounds (I i).ρ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∃ hj : 0 < j, ∀ᶠ k in atTop,
      let h := (I k).pair
      let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
      let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
      let z i := baseMaskGraph (r.smooth k).2.1 hj i
      let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
        (retainedMaskLabel i)
      ∀ R : Finset ℕ, (∑ i ∈ R, (graphClipNorm (p k) h (r.s k) (amplitudeLevel i • q i-z i))^2) +
        (∑ i ∈ R, (amplitudeLevel i)^2 * graphDefectPair (p k) h.2.1.continuous (q i) (q i)) ≤ η := by
  obtain ⟨L,hL⟩ := dyadicAmplitudeCutoff_lipschitz
  let C := baseMaskErrorConstant L
  obtain ⟨j₀,hj₀⟩ := exists_nat_gt (max 0 (C/η))
  filter_upwards [eventually_ge_atTop j₀] with j hj'
  have hj₀ := hj₀.trans_le (by exact_mod_cast hj' : (j₀:ℝ) ≤ j)
  have hj : 0 < j := by
    exact_mod_cast (le_max_left 0 (C/η)).trans_lt hj₀
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hLimit : C/j < η := (div_lt_iff₀ hjR).mpr (by
    have h₀ := (div_lt_iff₀ hη).mp ((le_max_right 0 (C/η)).trans_lt hj₀)
    simpa only [mul_comm] using h₀)
  exact ⟨hj,selected_full_mask_error_at_order I r p hj hL hLimit⟩

/-- The mass-only shadow of the full estimate, used for the fixed base
marker order. -/
theorem selected_baseMask_error_eventually (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ i, RoundDensityBounds (I i).ρ) {η : ℝ} (hη : 0 < η) :
    ∃ j : ℕ, ∃ hj : 0 < j, ∀ᶠ k in atTop,
      let h := (I k).pair
      let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
      let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
      let z i := baseMaskGraph (r.smooth k).2.1 hj i
      let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
        (retainedMaskLabel i)
      ∀ R : Finset ℕ, (∑ i ∈ R, ‖weightedH2Value (p k) (amplitudeLevel i • q i-z i)‖^2) +
        (∑ i ∈ R, (amplitudeLevel i)^2 * graphDefectPair (p k) h.2.1.continuous (q i) (q i)) ≤ η := by
  obtain ⟨j,hj,hj'⟩ := (selected_full_mask_error_eventually I r p hη).exists
  refine ⟨j,hj,?_⟩
  filter_upwards [hj'] with k hk
  dsimp only
  intro R
  exact (add_le_add (Finset.sum_le_sum fun i _ => graphClipNorm_controls_mass
    (by have := (I k).dim_ge; omega) (p k) (I k).pair (r.scale_pos k).le _) le_rfl).trans (hk R)

end YauGap.Endpoint
