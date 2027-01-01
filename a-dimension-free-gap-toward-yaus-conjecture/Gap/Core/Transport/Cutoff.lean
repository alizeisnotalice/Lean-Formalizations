module
public import Gap.Core.Transport.ZeroSet
public import Gap.Selection.PotentialPairing

/-! # Pointwise Fisher cost for the actual quartic cutoff derivative -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  {S : CommonPhysicalSources hn p h s ι}
variable (B : Range S c C T)

variable {ψ : ℝ → Amb n → ℝ} {dψ : ℝ → Amb n → Amb n}
open scoped TensorProduct

def fisherCost (S : CommonPhysicalSources hn p h s ι) (T : ℝ)
    (ψ : ℝ → Amb n → ℝ) (dψ : ℝ → Amb n → Amb n) :=
  ∫⁻ t, ∫⁻ x, ENNReal.ofReal (⟪A x (cutDerivative S ψ dψ t x),cutDerivative S ψ dψ t x⟫_ℝ /
    (S.weight x*ψ t x)) ∂weighted ρ ∂logTime T

theorem bivector_sq (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hA : Admissible x (A x)) (z : Amb n) :
    ‖sphereBivectorCLM n x (A x z)‖^2 ≤ ⟪A x z,z⟫_ℝ := by
  apply le_trans _ (potential_stress_apply_sq_le hA z)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [sphereBivectorCLM_apply,sphereBivector]
  apply (norm_bivector_le _ _).trans
  have hp : 0 < Real.sqrt n := by positivity
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),hx,inv_mul_cancel₀ hp.ne',one_mul]

theorem cut_source_cost (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    (hψ : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂weighted ρ,
      ψ t x ∈ Icc 0 1 ∧ (ψ t x = 0 → dψ t x = 0)) :
    sourceCost S T (bivectorSource S ψ dψ) ≤ fisherCost S T ψ dψ := by
  rw [cost_real S hs (bivector_zero S ψ dψ T)]
  apply lintegral_mono_ae
  filter_upwards [hψ] with t ht
  apply lintegral_mono_ae
  filter_upwards [ht,h.2.2.1.2.1,h.2.2.1.2.2.2.1] with x hx hnx hA
  apply ENNReal.ofReal_le_ofReal
  rcases ((S.weight_bounded hs.le).1 x).eq_or_lt with hw | hw
  · simp [hw.symm]
  rcases hx.1.1.eq_or_lt with hp | hp
  · have hd := hx.2 hp.symm
    unfold bivectorSource cutDerivative
    rw [hp.symm,hd,zero_smul,smul_zero,zero_add,map_zero,map_zero]
    simp
  · exact div_le_div₀ (hA.2.2.1 _) (bivector_sq hn hnx hA _)
      (mul_pos hw hp) (mul_le_of_le_one_right hw.le hx.1.2)

theorem cut_source_central (S : CommonPhysicalSources hn p h s ι)
    (hψ : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂weighted ρ,
      x ∉ centralBand c C s S.scale t → ψ t x = 0 ∧ dψ t x = 0) :
    centralSource S c C T (bivectorSource S ψ dψ) := by
  filter_upwards [hψ] with t ht
  filter_upwards [ht] with x hx
  intro he
  unfold bivectorSource cutDerivative
  rw [(hx he).1,(hx he).2,zero_smul,smul_zero,zero_add,map_zero,map_zero]

end YauGap.Transport
