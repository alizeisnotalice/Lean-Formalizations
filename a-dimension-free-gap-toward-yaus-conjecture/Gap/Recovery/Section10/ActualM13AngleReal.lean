module
public import Gap.Angular.CommonShortAnglesReal

@[expose] public noncomputable section
namespace YauGap.Geometry
open MeasureTheory Set Moving Endpoint Selection Recovery Comparison Heat Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- Literal mixed angular bracket equals the signed estimate's integrated
nonnegative real angle, with the orientation changed by actual symmetry. -/
theorem actual_m13_angle_real (Q : CommonPhysicalSources hn p pair s ι)
    {c C T η : ℝ} (B : Transport.Range Q c C T) (hη : η ∈ Ioc 0 1)
    (hT₁ : T≤1) (hCut : 2*cutoffTime T≤Q.U)
    (hN : (10^9:ℝ)*9≤ -Real.log T) (hLog : Real.log C≤3*(-Real.log T))
    {F : ℝ→Amb n→ℝ} (m : CommonMask Q c C T 1 F)
    {W : Amb n→ℝ} (hW : Charge W) (hLaw : raw (ρ*W)=Q.law) :
    let I t := RoundNormal.angularI n hn ρ A (η*t) ((W*F t) ∘ radial n) (W ∘ radial n)
    mixedTime T η (RoundNormal.angularI n hn ρ A) W W F =
      ENNReal.ofReal (∫t,I t∂logTime T) := by
  intro I
  have hG (t : ℝ) (ht : t ∈ Ioc 0 T) : Charge (W*F t) := hW.mul (m.mask t ht).charge
  have hi := (common_short_angles_real Q B hT₁ hCut hN hLog m hW hLaw hη).1
  have hPos : 0≤ᵐ[logTime T] I :=
    (ae_time T).mono fun t ht => (actual_angles_le_scalar hn p pair (mul_pos hη.1 ht.1) (hG t ht) hW).1.1
  rw [ofReal_integral_eq_lintegral_ofReal hi hPos]
  unfold mixedTime
  apply lintegral_congr_ae
  filter_upwards [ae_time T] with t ht
  have he₁ := (actual_pair hn p pair (η*t) (hG t ht) hW).1
  have he₂ := (actual_pair hn p pair (η*t) hW (hG t ht)).1
  change ENNReal.ofReal (RoundNormal.angularI n hn ρ A (η*t) (W ∘ radial n) ((W*F t) ∘ radial n)) =
    ENNReal.ofReal (RoundNormal.angularI n hn ρ A (η*t) ((W*F t) ∘ radial n) (W ∘ radial n))
  rw [←he₁,←he₂]
  exact (pair_comm hn (η*t) ((rho_charge p pair).mul (hG t ht)) ((rho_charge p pair).mul hW)
     (tangent_obs hn pair)).symm

end YauGap.Geometry
