module

public import Gap.Selection.PotentialScalarLimit

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem firstVariation_mono_budget {σ : Measure (Amb n)} {A : Amb n → End n}
    {F : Amb n → Amb n} {B C : ℝ} (h : HasFirstVariationStress σ A F B) (hBC : B ≤ C) :
    HasFirstVariationStress σ A F C := by
  obtain ⟨hF,hS,hA,hAdm,hLp,hTan,hM,hW⟩ := h
  exact ⟨hF,hS,hA,hAdm,hLp,hTan,hM.trans hBC,hW⟩

theorem potential_square_mass (hPair : SmoothPair ρ A) {a b : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    (∫ x, ρ x*(a x^2+b x^2) ∂round n) =
      massSq (weighted ρ) a + massSq (weighted ρ) b := by
  have hA := hPair.2.2.1
  have hi : Integrable (fun x => a x^2) (weighted ρ) := hA.integrable (ha.continuous.pow 2)
  have hj : Integrable (fun x => b x^2) (weighted ρ) := hA.integrable (hb.continuous.pow 2)
  unfold massSq
  rw [← integral_add hi hj,weighted_integral_eq_mul hPair]

theorem potential_weighted_stress_grad_sq_le (hn : 0 < n) (hPair : SmoothPair ρ A)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, ρ x*‖A x (gradS f x)‖^2 ∂round n) ≤ energy (weighted ρ) A f := by
  have hE := potential_stress_grad_bound hn hPair hf
  rwa [weighted_integral_eq_mul hPair] at hE

theorem potential_replacement_integrals :
    ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n) (hPair : SmoothPair ρ A)
      (s : ℝ) (_hs : 0 < s) (a b : Amb n → ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      (∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) →
      massSq (weighted ρ) a + massSq (weighted ρ) b ≤ M →
      energy (weighted ρ) A a + energy (weighted ρ) A b ≤ M →
      (∫ x, ‖gradS (Real.sqrt s • a) x‖^2 ∂round n) ≤ M →
      (∫ x, hsSq ((Real.sqrt s)⁻¹ • correctedTensor ρ A s a b x) ∂round n) ≤ M →
      ∀ φ : Amb n → ℝ, ContDiff ℝ ∞ φ → ∀ h > 0, h ≤ 1/2 →
      let Z := fun x => φ x - heatApply (kernel n) h φ x
      |∫ x, Z x * (a x)^2 ∂weighted ρ| ≤
          C*(roundSupNorm φ/(1+|Real.log h|) +
            h^(1/8 : ℝ) * Real.sqrt (∫ x, ‖gradS φ x‖^2 ∂round n)) ∧
      |∫ x, Z x * ‖gradS (Real.sqrt s • a) x‖^2 ∂round n| ≤
          C*(roundSupNorm φ/(1+|Real.log h|) +
            h^(1/8 : ℝ) * Real.sqrt (∫ x, ‖gradS φ x‖^2 ∂round n)) := by
  intro M hM
  let K := 20*M
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨C₁,hC₁,hOne⟩ := Paper.proposition_3_2 K hK
  obtain ⟨C₂,hC₂,hTwo⟩ := Paper.heat_replacement_difference K K hK hK
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),?_⟩
  intro n hn ρ A hPair s hs a b ha hb hab hMass hEnergy hGrad hTensor φ hφ h hh hh₁
  have hn₀ : 0 < n := by omega
  let v := Real.sqrt s • a
  let p := gradS v
  let U := potentialGradientTensor v
  let Z := fun x => (Real.sqrt s)⁻¹ • correctedTensor ρ A s a b x
  let g := fun x => φ x - heatApply (kernel n) h φ x
  let q := fun x => a x^2+b x^2
  let q₁ := fun x => (a x)^2 + (0:ℝ)^2
  let m₁ := fun x => ρ x*q₁ x
  let m₀ := fun x => ρ x*q x
  let m := fun x => ‖p x‖^2+m₀ x
  let u := fun x => ‖A x (gradS a x)‖^2
  let w := fun x => ‖A x (gradS b x)‖^2
  let c := fun x => hsSq (Z x)
  have hc : Continuous c := by
    let L : End n →ₗ[ℝ] TensorCoordinates n := Geometry.tensorCoordinates
    have hZ : ContDiff ℝ ∞ Z := ((contDiff_covD (contDiff_gradS ha)).const_smul s |>.add
      ((hPair.1.mul hb).smul (contDiff_proj.sub hPair.2.1))).const_smul _
    exact ((LinearMap.continuous_of_finiteDimensional L).comp hZ.continuous).norm.pow 2
  have hv : ContDiff ℝ ∞ v := ha.const_smul (Real.sqrt s)
  have hp := (contDiff_gradS hv).continuous
  have hq : Continuous q := (ha.continuous.pow 2).add (hb.continuous.pow 2)
  have hm₀ : Continuous m₀ := hPair.1.continuous.mul hq
  have hm₁ : Continuous m₁ := hPair.1.continuous.mul ((ha.continuous.pow 2).add continuous_const)
  have hm : Continuous m := (hp.norm.pow 2).add hm₀
  have hu : Continuous u := (hPair.2.1.continuous.clm_apply (contDiff_gradS ha).continuous).norm.pow 2
  have hw : Continuous w := (hPair.2.1.continuous.clm_apply (contDiff_gradS hb).continuous).norm.pow 2
  let vol := round n
  have hm₁P (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ m₁ x :=
    mul_nonneg (hPair.2.2.2 x hx).1.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hm₀P (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ m₀ x :=
    mul_nonneg (hPair.2.2.2 x hx).1.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmP (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ m x :=
    add_nonneg (sq_nonneg _) (hm₀P x hx)
  have huI : Integrable (fun x => ρ x*u x) vol :=
    (Smoothing.round_param n).integrable (hPair.1.continuous.mul hu)
  have hwI : Integrable (fun x => ρ x*w x) vol :=
    (Smoothing.round_param n).integrable (hPair.1.continuous.mul hw)
  have hcI : Integrable c vol := (Smoothing.round_param n).integrable hc
  have huB : (∫ x, ρ x*u x ∂vol) ≤ energy (weighted ρ) A a :=
    potential_weighted_stress_grad_sq_le hn₀ hPair ha
  have hwB : (∫ x, ρ x*w x ∂vol) ≤ energy (weighted ρ) A b :=
    potential_weighted_stress_grad_sq_le hn₀ hPair hb
  have hE₁ := hPair.2.2.1.energy_nonneg a
  have hE₂ := hPair.2.2.1.energy_nonneg b
  have hm₀B : (∫ x,m₀ x ∂vol) ≤ M := by rw [show (∫ x,m₀ x ∂vol) = _ from potential_square_mass hPair ha hb]; exact hMass
  have hm₁B : (∫ x,m₁ x ∂vol) ≤ M := by
    have hEq := potential_square_mass hPair ha (b := fun _ => 0) contDiff_const
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0)] at hEq
    rw [show (∫ x,m₁ x ∂vol) = massSq (weighted ρ) a from by
      simpa [m₁,q₁,massSq] using hEq]
    exact (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg (b _))).trans hMass
  have hmB : (∫ x,m x ∂vol) ≤ 2*M := by
    unfold m
    have hi : Integrable (fun x => ‖p x‖^2) vol := (Smoothing.round_param n).integrable (hp.norm.pow 2)
    rw [integral_add hi ((Smoothing.round_param n).integrable hm₀)]
    linarith only [hGrad,hm₀B]
  have hu0 (x : Amb n) : gradS (fun _ : Amb n => (0:ℝ)) x = 0 := by
    unfold gradS gradient
    rw [fderiv_const_apply,map_zero,map_zero]
  have hB₁ := potential_square_charge hn₀ hPair ha (g := fun _ => 0) contDiff_const
  have hB₀ := potential_square_charge hn₀ hPair ha hb
  have hBC := potential_compensated_stress hn₀ hPair hs ha hb hab
  have hl₁ : (∫ x, m₁ x ∂vol) +
      (∫ x, 8*ρ x*(u x+‖A x (gradS (fun _ => (0:ℝ)) x)‖^2) ∂vol) ≤ K := by
    have he : (fun x => 8*ρ x*(u x+‖A x (gradS (fun _ => (0:ℝ)) x)‖^2)) =
        fun x => 8*(ρ x*u x) := by
      funext x
      rw [hu0,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,mul_assoc]
    rw [he,integral_const_mul]
    unfold K
    linarith only [huB,hm₁B,hEnergy,hE₂,hM]
  have hl₀ : (∫ x, m₀ x ∂vol)+(∫ x, 8*ρ x*(u x+w x) ∂vol) ≤ K := by
    have he : (fun x => 8*ρ x*(u x+w x)) = fun x => 8*(ρ x*u x + ρ x*w x) := by
      funext x; ring
    rw [he,integral_const_mul,integral_add huI hwI]
    unfold K
    linarith only [huB,hwB,hm₀B,hEnergy,hM]
  have hlC : (∫ x, m x ∂vol) + (∫ x, 3*(c x+5*ρ x*u x+4*ρ x*w x) ∂vol) ≤ K := by
    have he : (fun x => 3*(c x+5*ρ x*u x+4*ρ x*w x)) = fun x =>
        3*(c x+5*(ρ x*u x)+4*(ρ x*w x)) := by funext x; ring
    have hj : Integrable (fun x => c x+5*(ρ x*u x)) vol := hcI.add (huI.const_mul _)
    rw [he,integral_const_mul,integral_add hj (hwI.const_mul _),
      integral_add hcI (huI.const_mul _),integral_const_mul,integral_const_mul]
    unfold K
    linarith only [huB,hwB,hmB,hEnergy,hTensor,hE₂,hM]
  have hRep₁ := hOne n hn _ _ _ (firstVariation_mono_budget hB₁ hl₁) φ hφ h hh hh₁
  have hRepC := hTwo n hn _ _ _ _ _ _ (firstVariation_mono_budget hBC hlC)
    (firstVariation_mono_budget hB₀ hl₀) φ hφ h hh hh₁
  have hR₁ : (∫ x,g x ∂weighted m₁) = ∫ x,g x*a x^2 ∂weighted ρ := by
    rw [firstVariation_weighted_integral hm₁ hm₁P,weighted_integral_eq_mul hPair]
    exact integral_congr_ae (ae_of_all _ fun x => by unfold m₁ q₁; norm_num; ring)
  have hRC : (∫ x,g x ∂weighted m)-(∫ x,g x ∂weighted m₀) =
      ∫ x, g x*‖p x‖^2 ∂vol := by
    rw [firstVariation_weighted_integral hm hmP,firstVariation_weighted_integral hm₀ hm₀P]
    have hg : Continuous g := hφ.continuous.sub ((heat_solves hn₀ hφ).2.1 h hh).continuous
    have hi : Integrable (fun x => m x*g x) (round n) :=
      (Smoothing.round_param n).integrable (hm.mul hg)
    have hj : Integrable (fun x => m₀ x*g x) (round n) :=
      (Smoothing.round_param n).integrable (hm₀.mul hg)
    rw [← integral_sub hi hj]
    exact integral_congr_ae (ae_of_all _ fun x => by change m x*g x-m₀ x*g x = _; unfold m; ring)
  let R := roundSupNorm φ/(1+|Real.log h|) +
    h^(1/8:ℝ)*Real.sqrt (∫ x, ‖gradS φ x‖^2 ∂round n)
  have hR : 0 ≤ R := by
    have hS : 0 ≤ roundSupNorm φ := Replacement.sup_nonneg hφ.continuous
    unfold R
    positivity
  change |∫ x,g x ∂weighted m₁| ≤ C₁*R at hRep₁
  change |(∫ x,g x ∂weighted m)-(∫ x,g x ∂weighted m₀)| ≤ C₂*R at hRepC
  rw [hR₁] at hRep₁
  rw [hRC] at hRepC
  exact ⟨hRep₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR),
    hRepC.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)⟩

end YauGap.Selection
