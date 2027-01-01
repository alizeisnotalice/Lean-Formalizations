module

public import Gap.Recovery.AnnulusKillingHeat
public import Gap.Recovery.WeightedAnnulusHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace TensorProduct Moving
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

theorem fixedSpaceGradientEnergy_eqOn_round (hn : 0 < n)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F G : Amb n → V} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (he : ∀ x, ‖x‖ = Real.sqrt n → F x = G x) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    fixedSpaceGradientEnergy F x = fixedSpaceGradientEnergy G x := by
  rw [← fixedSpaceGradientEnergy_coordinates hF,← fixedSpaceGradientEnergy_coordinates hG]
  apply Finset.sum_congr rfl
  intro i _
  let A := innerSL ℝ (stdOrthonormalBasis ℝ V i)
  have h := gradS_eqOn_round hn (A.contDiff.comp hF) (A.contDiff.comp hG)
    (fun y hy => congrArg A (he y hy)) hx
  exact congrArg (fun v : Amb n => ‖v‖^2) h

theorem fixedSpaceHeat_continuousOn_annulus (hn : 0 < n)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : Amb n → V} (hF : Continuous F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun p : Amb n × ℝ => fixedSpaceHeat n p.2 F p.1)
      (univ ×ˢ Icc a b) := by
  let c := fun t => max a (min b t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  let J := fun (p : Amb n × ℝ) (y : Amb n) => kernel n (c p.2) p.1 y • F y
  have hK : Continuous (fun z : (Amb n × ℝ) × Amb n => kernel n (c z.1.2) z.1.1 z.2) :=
    continuousOn_univ.mp <| (kernel_joint_smooth hn).continuousOn.comp
      ((((hc.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd).continuousOn)
      (fun p _ => ⟨⟨ha.trans_le (le_max_left _ _),mem_univ _⟩,mem_univ _⟩)
  have hJ : Continuous (Function.uncurry J) := hK.smul (hF.comp continuous_snd)
  refine ((Smoothing.round_param n).continuous_integral hJ).continuousOn.congr ?_
  intro p hp
  have he : c p.2 = p.2 := by dsimp [c]; rw [min_eq_right hp.2.2,max_eq_right hp.2.1]
  change fixedSpaceHeat n p.2 F p.1 = fixedSpaceHeat n (c p.2) F p.1
  rw [he]

/-- The transported derivative contribution to the annulus gradient,
with the one-form source dual budget and the actual round trace. -/
theorem actual_annulus_transported_derivative (hn : 2 ≤ n)
    {ρ V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : ContDiff ℝ ∞ V) (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    {l B D : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ B)
    {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R)
    (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n R Y)^2 ≤ D*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)) :
    (∫ x, ‖∫ t in l/2..l, fixedSpaceHeat n t (killingCurrent R) x‖^2*V x ∂weighted ρ) ≤
      27*B*D/(1-Real.exp (-1)) := by
  let X := killingCurrent R
  let P := fun t => fixedSpaceHeat n t X
  let hn₀ : 0 < n := by omega
  let a := l/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < l := by dsimp [a]; linarith
  have hX : ContDiff ℝ ∞ X := killingCurrent_smooth hR
  have hρ₀ : ∀ᵐ x ∂round n, 0 ≤ ρ x := (round_support n).mono fun x hx => (h.2.2.2 x hx).1.le
  have hVa : ∀ᵐ x ∂round n, 0 ≤ V x := (round_support n).mono hV₀
  have hc : 0 < 1-Real.exp (-1) := by rw [sub_pos,Real.exp_lt_one_iff]; norm_num
  let K := B/(1-Real.exp (-1))
  have hK : 0 ≤ K := div_nonneg hB hc.le
  have hL (t : ℝ) (ht : l/4 ≤ t) : (∫ x, ‖P t x‖^2 ∂round n) ≤ 9*D/l := by
    have ht₀ : 0 < t := (show 0 < l/4 by positivity).trans_le ht
    have hi := fixedSpaceHeat_killingCurrent_sq hn ht₀ hl hD hR hDual
    have h₁ : t⁻¹ ≤ 4/l := by
      rw [show 4/l=(l/4)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) ht
    have h₂ : 4 ≤ 4/l := (le_div_iff₀ hl).mpr (by linarith)
    have h3 : (9:ℝ)/l = l⁻¹+4/l+4/l := by ring
    have h4 : l⁻¹+4+t⁻¹ ≤ 9/l := by
      rw [h3]
      linarith only [h₁,h₂]
    exact hi.trans ((mul_le_mul_of_nonneg_left h4 hD).trans_eq (by ring))
  have hSlice (t : ℝ) (ht : t ∈ Icc a l) :
      (∫ x, ‖P t x‖^2 * V x ∂weighted ρ) ≤ K*(27*D/l^2) := by
    let r := t/2
    have ht₀ : 0 < t := ha.trans_le ht.1
    have hr : 0 < r := half_pos ht₀
    have heq : l/4 ≤ r := by have h' := ht.1; dsimp [a,r] at *; linarith
    have hrF : ContDiff ℝ ∞ (P r) := fixedSpaceHeat_smooth hn₀ hr hX
    have htF : ContDiff ℝ ∞ (P t) := fixedSpaceHeat_smooth hn₀ ht₀ hX
    have hEq (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : P t x = fixedSpaceHeat n r (P r) x := by
      simpa only [show r+r=t by dsimp [r]; ring] using fixedSpaceHeat_semigroup hn₀ hr hr hX hx
    have hGradEq : (∫ x,fixedSpaceGradientEnergy (P t) x ∂round n) =
        ∫ x,fixedSpaceGradientEnergy (fixedSpaceHeat n r (P r)) x ∂round n :=
      integral_congr_ae ((round_support n).mono fun _ hx => fixedSpaceGradientEnergy_eqOn_round hn₀
        htF (fixedSpaceHeat_smooth hn₀ hr hrF) hEq hx)
    have hG : (∫ x,fixedSpaceGradientEnergy (P t) x ∂round n) ≤ 18*D/l^2 := by
      rw [hGradEq]
      have hT : (2*r)⁻¹ ≤ 2/l := by
        rw [show 2/l=(l/2)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) (by linarith only [heq])
      refine (fixedSpaceHeat_grad_sq_le hn₀ hr hrF).trans ((mul_le_mul hT (hL r heq)
        (integral_nonneg fun _ => sq_nonneg _) (by positivity)).trans_eq ?_)
      field_simp
      ring
    have hI₁ : Integrable (fun x => l⁻¹*‖P t x‖^2) (round n) :=
      (round_integrable_of_continuous (htF.continuous.norm.pow 2)).const_mul _
    have hI₂ := round_integrable_of_continuous (fixedSpaceGradientEnergy_continuous htF)
    have hTrace := actual_round_weighted_positive_trace_fixedSpace hn₀ h.1.continuous hV.continuous
      htF hl hB hρ₀ hVa hJ
    have hC : (∫ x,l⁻¹*‖P t x‖^2+fixedSpaceGradientEnergy (P t) x ∂round n) ≤ 27*D/l^2 := by
      rw [integral_add hI₁ hI₂,integral_const_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hL t (by
        have ht' := ht.1; dsimp [a] at ht'; linarith)) (inv_nonneg.mpr hl.le)) hG).trans_eq (by
          field_simp
          ring)
    exact hTrace.trans (mul_le_mul_of_nonneg_left hC hK)
  let f := ρ*V
  let g := fun (x : Amb n) (t : ℝ) => Real.sqrt (f x) • P t x
  have hf : Continuous f := h.1.continuous.mul hV.continuous
  have hfc : ContinuousOn (Function.uncurry g) ((univ : Set (Amb n)) ×ˢ Icc a l) :=
    ((Real.continuous_sqrt.comp (hf.comp continuous_fst)).continuousOn.smul
      (fixedSpaceHeat_continuousOn_annulus hn₀ hX.continuous ha hab.le))
  have hFpos (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ f x :=
    mul_nonneg (h.2.2.2 x hx).1.le (hV₀ x hx)
  have hRaw (t : ℝ) (ht : t ∈ Icc a l) : (∫ x, ‖g x t‖^2 ∂round n) ≤ K*(27*D/l^2) := by
    have he : (∫ x, ‖g x t‖^2 ∂round n) = ∫ x, ‖P t x‖^2*V x ∂weighted ρ := by
      rw [weighted_integral_eq_mul h]
      apply integral_congr_ae
      exact (round_support n).mono fun x hx => by
        change ‖Real.sqrt (f x) • P t x‖^2 = ρ x*(‖P t x‖^2*V x)
        rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hFpos x hx)]
        dsimp [f]
        ring
    exact he.trans_le (hSlice t ht)
  have hInt := round_timeIntegral_sq_le hab hfc hRaw
  have hFinal : (∫ x, ‖∫ t in a..l,g x t‖^2 ∂round n) =
      ∫ x, ‖∫ t in a..l,P t x‖^2*V x ∂weighted ρ := by
    rw [weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact (round_support n).mono fun x hx => by
      change ‖∫ t in a..l,Real.sqrt (f x) • P t x‖^2 =
        ρ x*(‖∫ t in a..l,P t x‖^2*V x)
      rw [intervalIntegral.integral_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow,Real.sq_sqrt (hFpos x hx)]
      dsimp [f]
      ring
  rw [hFinal] at hInt
  exact hInt.trans (by
    change (l-a)^2*(K*(27*D/l^2)) ≤ 27*B*D/(1-Real.exp (-1))
    dsimp [a]
    have he : (l-l/2)^2*(K*(27*D/l^2)) = (27/4)*K*D := by field_simp; ring
    rw [he]
    change 27/4*K*D ≤ _
    have he' : 27*B*D/(1-Real.exp (-1)) = 27*K*D := by dsimp [K]; ring
    rw [he']
    nlinarith [mul_nonneg hK hD])

end YauGap.Recovery
