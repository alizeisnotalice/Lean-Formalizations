module
public import Gap.Core.Transfer.Spatial
public import Gap.Geometry.CorrectedContraction

/-! # Joint angular, projection and wedge transfer for one marked time -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l B : ℝ}

theorem Marker.mass_bound (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hm : Marker ρ s F G) :
    massSq (weighted ρ) F ≤ massSq (weighted ρ) G := by
  have hh := (corrected_energy_mass_contract hn h hs hm.smooth hm.residual hm.eqn).2.1
  rwa [add_sub_cancel] at hh

def jointTransfer (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (s l : ℝ) (w F : Amb n → ℝ) :=
  heatProjection hn l ρ A w F + s⁻¹ *
    (RoundNormal.angularI n hn ρ A l ((fun x => F x^2) ∘ radial n) (w ∘ radial n) +
     RoundNormal.angularIHat n hn ρ A l ((fun x => F x^2) ∘ radial n) (w ∘ radial n)) +
    volumeWedge n l ρ A w F

theorem joint_arithmetic {P I J V : ℝ} (hs : 0 < s)
    (ht : P + s⁻¹*I ≤ K) (hj : J ≤ 2*I + s*B*H) (hv : V ≤ 2*P + B*H) :
    P + s⁻¹*(I+J) + V ≤ 3*K+2*B*H := by
  have h₁ := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hs.le)
  rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul] at h₁
  linarith only [ht,h₁,hv]

theorem joint_at {hn : 0 < n} {h : SmoothPair ρ A} {hw : ContDiff ℝ ∞ w}
    {hs : 0 < s} {hl : 0 < l} (hc : ChargeAt hn h hw hs hl W M K)
    (hM : 0 ≤ M) (hW : ∀ᵐ x ∂weighted ρ, 0 ≤ W x) (hB : 0 ≤ B)
    (hd : Window ρ w l (fun _ => s*B))
    (hm : Marker ρ s F G) (hG : Bounded M G) (hg : Supported W M G)
    (hGW : ∀ᵐ x ∂weighted ρ, (G x)^2 ≤ M*W x)
    (hu : massSq (weighted ρ) G + energy (weighted ρ) A G ≤ H) :
    jointTransfer hn ρ A s l w F ≤ 3*factor M*((1+2*M)*K+H)+2*B*H := by
  have hmG : 0 ≤ massSq (weighted ρ) G := integral_nonneg fun _ => sq_nonneg _
  have hμ : massSq (weighted ρ) F ≤ H := (hm.mass_bound hn h hs).trans
    ((le_add_of_nonneg_right (h.2.2.1.energy_nonneg G)).trans hu)
  have he : energy (weighted ρ) A G ≤ H := (le_add_of_nonneg_left hmG).trans hu
  have hv := (hm.bounds hn h hs he).2.2.1
  have hk : Cost (weighted ρ) (fun x => F x^2*(s*B)) (s*B*H) := by
    refine ⟨(h.2.2.1.integrable (hm.smooth.continuous.pow 2)).mul_const _,?_⟩
    rw [integral_mul_const,mul_comm _ (s*B)]
    exact mul_le_mul_of_nonneg_left hμ (mul_nonneg hs.le hB)
  have hdF : Cost (round n) (fun x => ‖gradS F x‖^2*(s*B)) (B*H) := by
    refine ⟨((isotropic_round_stress hn).integrable ((contDiff_gradS hm.smooth).continuous.norm.pow 2)).mul_const _,?_⟩
    rw [integral_mul_const]
    change volE F*(s*B) ≤ B*H
    linarith only [mul_le_mul_of_nonneg_left hv hB]
  rw [jointTransfer,← heatNormal_eq hn h hl hm.smooth.continuous.measurable
    (hm.abs_le hn h hs hG) hw.continuous.measurable hc.bounded,mul_assoc (3:ℝ)]
  exact joint_arithmetic hs (projection_at hc hM hW hm hG hg hGW he)
    (normal_replace hn hl h hw hm.smooth.continuous hd hk)
    (wedge_replace hn hl h hw.continuous hm.smooth hd hdF)

end YauGap.Transfer
