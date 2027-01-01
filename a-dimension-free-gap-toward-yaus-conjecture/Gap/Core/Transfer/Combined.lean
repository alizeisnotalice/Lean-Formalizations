module
public import Gap.Core.Transfer.Angle
public import Gap.Core.Transfer.Absorb
public import Gap.Core.Transfer.Intrinsic

/-! # Simultaneous absorption with constants independent of scale and dimension -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def factor (M : ℝ) : ℝ := 20*M+5*M^2

theorem combine {P I T N D B Z R V C X Y : ℝ} (hs : 0 < s)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (heq : 0 = -s⁻¹*T - s⁻¹*N + s⁻¹*B - s*V + D + C)
    (ht : |T| ≤ 2*M*(Z+R)) (hn : |N| ≤ 2*M*(X+Y))
    (hz : Z+X ≤ s*K) (hr : R+Y ≤ s*H)
    (hv : s*|V| ≤ 2*M*(K+H))
    (hb : B + 1/2*I ≤ M/2*(s*K))
    (hd : D + 1/2*P ≤ 2*M*(K+H) + M^2/2*K)
    (hc : C ≤ M*((H+H)+2*M*K)+M*(H+H)) :
    P + s⁻¹*I ≤ factor M*(K+H) := by
  have htn : -s⁻¹*T - s⁻¹*N ≤ 2*M*(K+H) := by
    have h1 : -T-N ≤ s*(2*M*(K+H)) := by
      linarith only [(abs_le.mp ht).1,(abs_le.mp hn).1,
        mul_le_mul_of_nonneg_left (add_le_add hz hr) (by positivity : 0 ≤ 2*M)]
    rw [show -s⁻¹*T-s⁻¹*N = s⁻¹*(-T-N) by ring,inv_mul_le_iff₀ hs]
    exact h1
  have hang : s⁻¹*B + 1/2*(s⁻¹*I) ≤ M/2*K := by
    rw [show s⁻¹*B + 1/2*(s⁻¹*I) = s⁻¹*(B+1/2*I) by ring,inv_mul_le_iff₀ hs]
    linarith only [hb]
  have hx := (mul_le_mul_of_nonneg_left (neg_le_abs V) hs.le).trans hv
  unfold factor
  linarith only [htn,hang,hx,hd,hc,heq,mul_nonneg hM hK,mul_nonneg (sq_nonneg M) hH]

def localTensor (ρ : Amb n → ℝ) (A U : Amb n → End n) (s : ℝ)
    (L w : Amb n → ℝ) (x : Amb n) :=
  s • hessS L x + (roundChargeTensor ρ A w x - U x)

theorem cont_localTensor (h : SmoothPair ρ A) (hU : IsRoundSymmetricTensor U)
    (hL : ContDiff ℝ ∞ L) (hw : ContDiff ℝ ∞ w) :
    Continuous (localTensor ρ A U s L w) :=
  ((continuous_const (y := s)).smul (contDiff_covD (contDiff_gradS hL)).continuous).add
    (((h.1.continuous.mul hw.continuous).smul (contDiff_proj.continuous.sub
      h.2.1.continuous)).sub hU.smooth.continuous)

end YauGap.Transfer
