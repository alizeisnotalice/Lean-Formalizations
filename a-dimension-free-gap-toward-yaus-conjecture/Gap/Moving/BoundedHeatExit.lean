module

public import Gap.Moving.DyadicGaussianExit
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

variable {n : ℕ}

/-- The density left at a fixed positive distance from the support goes to
zero after any number of bisections. A fixed-input density bound suffices
for this terminal error and does not enter the Gaussian prefactor. -/
theorem measureHeat_restricted_gaussian_exit (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D B s t C A L : ℝ} (hD : 0 < D) (hB : 16*D ≤ B) (hs : 0 < s) (hst : s ≤ t)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hΛ : 8 ≤ B^2*t/(2048*D*s))
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hF : ∀ k y, ‖y‖ = Real.sqrt n → measureHeat σ (dyadicHeatTime s k) y ≤ A*(2 : ℝ)^k)
    (hσL : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ C})
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxB : C+B ≤ g x) :
    measureHeat σ s x ≤ 8*A*Real.exp (-(B^2*t/(2048*D*s))) := by
  have ht := hs.trans_le hst
  have hBp : 0 < B := (show 0 < (16:ℝ)*D by positivity).trans_le hB
  let γ := B^2*t/(256*D*s)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let R := fun k : ℕ => 2*L*Real.exp (-γ*(2:ℝ)^k)
  have hRp (k : ℕ) : 0 ≤ R k := by dsimp [R]; positivity
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have hPow := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
    have hArg := (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)).2 hPow
    have hExp := Real.tendsto_exp_atBot.comp hArg
    simpa only [Function.comp_apply,mul_zero] using hExp.const_mul (2*L)
  refine dyadic_heat_gaussian_exit hn hσ hg hD hB hs hst hA hΛ hTail hF hRp hRlim ?_ hx hxB
  intro k y hy hyb
  let d := dyadicHeatTime s k
  have hd := dyadicHeatTime_positive hs k
  have hdt : d ≤ t := (div_le_self hs.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hst
  let Z := {z | g z ≤ C}
  let E := {z | B/4 < |g z-g y|}
  have hZE : Z ⊆ E := by
    intro z hz
    have hz' : g z ≤ C := hz
    have hyb' : C+B/2+(B/2)*(7/8 : ℝ)^k ≤ g y := by simpa only [dyadicLevelBuffer,add_assoc] using hyb
    have hbuf : 0 ≤ B/2*(7/8 : ℝ)^k := by positivity
    have hAbs := neg_le_abs (g z-g y)
    change B/4 < |g z-g y|
    linarith only [hyb',hz',hbuf,hAbs,hBp]
  have hσE : σ ≤ ENNReal.ofReal L • (round n).restrict E := by
    apply hσL.trans
    gcongr
  have hI : Integrable (kernel n d y) (round n) := (isotropic_round_stress hn).integrable
    (kernel_slice hn hd y).continuous
  have hK : 0 ≤ᵐ[(round n).restrict E] kernel n d y :=
    ae_restrict_of_ae ((round_support n).mono fun z hz => (kernel_positive hn hd hy hz).le)
  have hJ := integral_mono_measure hσE (Measure.ae_smul_measure hK _) (hI.restrict.smul_measure ENNReal.ofReal_lt_top.ne)
  change measureHeat σ d y ≤ _ at hJ
  rw [integral_smul_measure,ENNReal.toReal_ofReal hL,smul_eq_mul] at hJ
  have hB' : 2*(D/t)*d ≤ B/4 := by
    have hh := mul_le_mul_of_nonneg_left hdt (show 0 ≤ 2*(D/t) by positivity)
    have he : 2*(D/t)*t = 2*D := by field_simp [ht.ne']
    rw [he] at hh
    linarith only [hh,hB,hD]
  have hG := hTail y hy d ⟨hd,hdt⟩ (B/4) hB'
  have he : -((B/4)^2*t/(16*D*d)) = -γ*(2:ℝ)^k := by
    dsimp [d,dyadicHeatTime,γ]
    field_simp [hD.ne',hs.ne']
    <;> ring
  rw [he] at hG
  exact hJ.trans ((mul_le_mul_of_nonneg_left hG hL).trans_eq (by dsimp [R]; ring))

end YauGap.Moving
