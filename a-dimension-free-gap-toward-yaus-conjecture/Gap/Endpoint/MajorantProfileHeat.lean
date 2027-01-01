module

public import Gap.Endpoint.ActualMajorantCutoff
public import Gap.Endpoint.LocalizedGraphProfileHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal Topology

variable {n : ℕ}

private theorem cutoff_derivs_zero_above {χ : ℝ → ℝ} {A : ℝ}
    (hχ₀ : ∀ x ≥ A, χ x = 0) {x : ℝ} (hx : A < x) :
    deriv χ x = 0 ∧ deriv (deriv χ) x = 0 := by
  have he : χ =ᶠ[𝓝 x] fun _ => 0 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Ioi A from Ioi_mem_nhds hx).mono fun y hy => hχ₀ y hy.le
  refine ⟨he.deriv_eq.trans (deriv_const _ _),?_⟩
  have hD : deriv χ =ᶠ[𝓝 x] fun _ => 0 :=
    he.deriv.trans (Eventually.of_forall fun _ => deriv_const _ _)
  exact hD.deriv_eq.trans (deriv_const _ _)

/-- On the upper-cutoff support the reflected majorant is separated
from zero and has derivative bounded away from zero. This converts
the genuine weak square heat budget to the majorant profile jets. -/
theorem localized_reflected_graph_profile_heat
    {K : ℝ} (hK : 0 < K) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχC : HasCompactSupport χ) (hχ₀ : ∀ y ≥ 4*K, χ y = 0) :
    ∃ C ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (u : RoundDomain n)
      (hu₀ : ∀ᵐ y ∂round n, 0 ≤ roundH2Value u y)
      {a : Amb n → ℝ} {da : Amb n → Amb n} {La : Amb n → ℝ}
      (ha : BoundedWeakRound a da La 1)
      {S : Set (Amb n)} (hS : MeasurableSet S)
      (hInner : ∀ᵐ y ∂round n, y ∈ S → a y = 1)
      {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (t E : ℝ),
      let Φ := reflectedQuarticProfile K
      let z := weakProfile u Φ
      let dz := weakProfileGradient u Φ
      let Lz := weakProfileLaplacian u Φ
      positiveHeatPrimitive n t (fun y => (a y)^2*‖dz y‖^2+2*(a y)^2*z y*|Lz y|) x ≤ ENNReal.ofReal E →
      positiveHeatPrimitive n t (S.indicator (fun y => |weakProfileLaplacian u χ y|+
        ‖weakProfileGradient u χ y‖^2)) x ≤ ENNReal.ofReal (C*E) := by
  have hχ₁ : ContDiff ℝ 1 (deriv χ) := (show ContDiff ℝ (1+1) χ from hχ).deriv'
  obtain ⟨D,hD,hD'⟩ := exists_abs_bound_of_compact_support hχ₁.continuous hχC.deriv
  obtain ⟨E₀,hE₀,hE₀'⟩ := exists_abs_bound_of_compact_support hχ₁.continuous_deriv_one hχC.deriv.deriv
  let q := 2*K
  let α := 4*q^3
  let β := q^4
  let γ := 12*(6*K)^2
  let C := D/(2*α*β)+(D*γ/α+D^2+E₀)/α^2
  have hq : 0 < q := by unfold q; positivity
  have hα : 0 < α := by unfold α; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hγ : 0 ≤ γ := by unfold γ; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro n hn u hu₀ a da La ha S hS hInner x hx t E
  dsimp only
  intro hHeat
  let μ := round n
  let Φ := reflectedQuarticProfile K
  let z := weakProfile u Φ
  let dz := weakProfileGradient u Φ
  let Lz := weakProfileLaplacian u Φ
  let w := weakProfile u χ
  let dw := weakProfileGradient u χ
  let Lw := weakProfileLaplacian u χ
  let P := S.indicator (fun y => |Lw y|+‖dw y‖^2)
  let Q y := (a y)^2*‖dz y‖^2+2*(a y)^2*z y*|Lz y|
  have hZbounds : ∀ᵐ y ∂μ, z y ∈ Icc 0 ((6*K)^4) := hu₀.mono fun y hy => by
    change reflectedQuarticProfile K (roundH2Value u y) ∈ _
    rw [(reflectedQuarticProfile_jets hK hy).1]
    refine ⟨pow_nonneg (le_max_right _ _) _,pow_le_pow_left₀ (le_max_right _ _) ?_ _⟩
    exact max_le (by linarith only [hy]) (by positivity)
  have hZ := BoundedWeakRound.profile (hn := hn) u (reflectedQuarticProfile_smooth K)
    (reflectedQuarticProfile_compact K) (hZbounds.mono fun _ hy => by rw [abs_of_nonneg hy.1]; exact hy.2)
  have hwJet := roundVolumeHOne_capped_comp u hχ hχC
  have hP : Integrable P μ := ((composedWeakLaplacian_integrable u hχ hχC).neg.abs.add
    (hwJet.2.1.integrable_norm_pow (p := 2) (by norm_num))).indicator hS
  have haSq : ∀ᵐ y ∂μ, ‖(a y)^2‖ ≤ 1 := ha.abs_bound.mono fun y hy => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hy
  have hZa : Integrable (fun y => z y*|Lz y|) μ :=
    hZ.integrable.abs.bdd_mul hZ.jet.1.aestronglyMeasurable (hZ.abs_bound.mono fun _ hy => Real.norm_eq_abs _ ▸ hy)
  have hQ : Integrable Q μ := by
    have hA := ha.jet.1.aestronglyMeasurable.pow 2
    apply ((hZ.jet.2.1.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul hA haSq).add
      ((hZa.bdd_mul hA haSq).const_mul 2) |>.congr
    exact Eventually.of_forall fun y => by dsimp only [Q,Pi.add_apply,Pi.pow_apply]; ring
  have hDom : P ≤ᵐ[μ] C • Q := by
    filter_upwards [hInner,hu₀,hZbounds] with y hy huY hz
    let U := roundH2Value u y
    let V := ‖roundH2Gradient u y‖^2
    let L := roundH2D n u y
    have hV : 0 ≤ V := sq_nonneg _
    have hQy : 0 ≤ Q y := by
      have := hz.1
      unfold Q
      positivity
    change S.indicator (fun y => |Lw y|+‖dw y‖^2) y ≤ C*Q y
    by_cases hSy : y ∈ S
    · rw [indicator_of_mem hSy]
      by_cases hUy : U ≤ 4*K
      · let v := 6*K-U
        have hvQ : q ≤ v := by unfold q v; linarith only [hUy]
        have hv : 0 ≤ v := hq.le.trans hvQ
        have hvK : v ≤ 6*K := sub_le_self _ huY
        obtain ⟨h0,h1,h2⟩ := reflectedQuarticProfile_jets hK huY
        change Φ U = (max v 0)^4 at h0
        change deriv Φ U = -4*(max v 0)^3 at h1
        change deriv (deriv Φ) U = 12*(max v 0)^2 at h2
        rw [max_eq_left hv] at h0 h1 h2
        have hZbeta : β ≤ z y := by
          change β ≤ Φ U
          rw [h0]
          exact pow_le_pow_left₀ hq.le hvQ 4
        have hβL : 2*β*|Lz y| ≤ 2*z y*|Lz y| := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZbeta (by norm_num)) (abs_nonneg _)
        have hPower : α ≤ 4*v^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hvQ 3) (by norm_num)
        have hG : α^2*V ≤ ‖dz y‖^2 := by
          change α^2*V ≤ ‖deriv Φ U • roundH2Gradient u y‖^2
          rw [h1,norm_smul,Real.norm_eq_abs]
          have hzAbs : |-4*v^3| = 4*v^3 := by
            rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg hv 3))]
            ring
          rw [hzAbs]
          have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.le hPower 2) hV
          exact hp.trans_eq (by unfold V; ring)
        have hL : α*|L| ≤ |Lz y|+γ*V := by
          have hDer := mul_le_mul_of_nonneg_right hPower (abs_nonneg L)
          have hDv : 12*v^2 ≤ γ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvK 2) (by norm_num)
          have he : -(4*v^3)*L = -Lz y+12*v^2*V := by
            change -(4*v^3)*L = -(-(deriv Φ U*L-deriv (deriv Φ) U*V))+12*v^2*V
            rw [h1,h2]
            ring
          have hAbs : (4*v^3)*|L| ≤ |Lz y|+12*v^2*V := by
            calc
              _ = |-(4*v^3)*L| := by rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4*v^3)]
              _ ≤ _ := by
                rw [he]
                apply (abs_add_le _ _).trans_eq
                rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ 12*v^2*V)]
          exact hDer.trans (hAbs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hDv hV)))
        have hGrad : ‖dw y‖^2 ≤ D^2*V := by
          change ‖deriv χ U • roundH2Gradient u y‖^2 ≤ _
          rw [norm_smul,Real.norm_eq_abs,mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hD' _) 2) hV
        have hLap : |Lw y| ≤ D*|L|+E₀*V := by
          change |-(deriv χ U*L-deriv (deriv χ) U*V)| ≤ _
          rw [abs_neg]
          apply (abs_sub _ _).trans
          simp only [abs_mul,abs_of_nonneg hV]
          exact add_le_add (mul_le_mul_of_nonneg_right (hD' _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hE₀' _) hV)
        have hLp := mul_le_mul_of_nonneg_left hL (show 0 ≤ D/α by positivity)
        have hGp := mul_le_mul_of_nonneg_left hG (show 0 ≤ (D*γ/α+D^2+E₀)/α^2 by positivity)
        have hZp := mul_le_mul_of_nonneg_left hβL (show 0 ≤ D/(2*α*β) by positivity)
        have hEq₁ : (D/α)*(α*|L|) = D*|L| := by field_simp [hα.ne']
        have hEq₂ : ((D*γ/α+D^2+E₀)/α^2)*(α^2*V) = (D*γ/α+D^2+E₀)*V := by
          field_simp [hα.ne']
        have hEq₃ : D/(2*α*β)*(2*β*|Lz y|) = (D/α)*|Lz y| := by field_simp [hα.ne',hβ.ne']
        have hQe : Q y = ‖dz y‖^2+2*z y*|Lz y| := by simp [Q,hy hSy]
        rw [hEq₁] at hLp
        rw [hEq₂] at hGp
        rw [hEq₃] at hZp
        have hZ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz.1) (abs_nonneg (Lz y))
        have hA : 0 ≤ D/(2*α*β) := by positivity
        have hB : 0 ≤ (D*γ/α+D^2+E₀)/α^2 := by positivity
        calc
          _ ≤ (D/α)*(|Lz y|+γ*V)+E₀*V+D^2*V := by
            exact add_le_add (hLap.trans (add_le_add hLp le_rfl)) hGrad
          _ = (D/α)*|Lz y|+(D*γ/α+D^2+E₀)*V := by ring
          _ ≤ (D/(2*α*β))*(2*z y*|Lz y|)+((D*γ/α+D^2+E₀)/α^2)*‖dz y‖^2 :=
            add_le_add hZp hGp
          _ ≤ C*Q y := by
            rw [hQe]
            unfold C
            nlinarith only [mul_nonneg hA (sq_nonneg ‖dz y‖),mul_nonneg hB hZ]
      · obtain ⟨hD0,hDD0⟩ := cutoff_derivs_zero_above hχ₀ (lt_of_not_ge hUy)
        have hzG : dw y = 0 := by change deriv χ U • roundH2Gradient u y = 0; rw [hD0,zero_smul]
        have hzL : Lw y = 0 := by change -(deriv χ U*L-deriv (deriv χ) U*V) = 0; simp [hD0,hDD0]
        rw [hzG,hzL]
        simpa using mul_nonneg hC hQy
    · rw [indicator_of_notMem hSy]
      exact mul_nonneg hC hQy
  apply (positiveHeatPrimitive_mono_source hn hx hP (hQ.const_mul C) hDom).trans
  change positiveHeatPrimitive n t (C • Q) x ≤ _
  rw [positiveHeatPrimitive_smul n hC,ENNReal.ofReal_mul hC]
  exact mul_le_mul' le_rfl hHeat

end YauGap.Endpoint
