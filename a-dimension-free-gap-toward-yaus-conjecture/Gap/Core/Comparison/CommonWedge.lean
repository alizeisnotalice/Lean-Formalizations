module
public import Gap.Core.Comparison.Spatial

/-! # Both exterior comparison bounds for the family of physical sources -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  (S : CommonPhysicalSources hn p h s ι)

variable {D c C η T r t : ℝ} {F : ℝ → Amb n → ℝ}

def transverse (v : ℝ → Amb n → Amb n) (r : ℝ) (ρ : Amb n → ℝ)
    (A : Amb n → End n) (W : Amb n → ℝ) (F : ℝ → Amb n → ℝ) (t : ℝ) (x : Amb n) :=
  wedgeDensity n (r*t) ρ A (W*F t) x (v t x)

def projectedMass (hn : 0 < n) (v : ℝ → Amb n → Amb n) (r : ℝ) (ρ : Amb n → ℝ)
    (A : Amb n → End n) (W : Amb n → ℝ) (F : ℝ → Amb n → ℝ) (t : ℝ) (x : Amb n) :=
  directionCost hn (r*t) ρ A (W*F t) x (v t x)

theorem common_wedge (m : CommonMask S c C T D F) (hr : r ∈ Ioc 0 1)
    (hW : Charge W) (he : raw (ρ*W) = S.law)
    {Y : ℝ → Amb n → Amb n} (hY : Measurable (Function.uncurry Y))
    (htan : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂round n, ⟪Y t x,x⟫_ℝ = 0) :
    spatial (round n) T (transverse Y r ρ A W F) ≤
      2*spatial (round n) T (projectedMass hn Y r ρ A W F) +
      spatial (round n) T (fun t x => ‖Y t x‖^2*profile S.scale s c C r D t x) := by
  apply spatial_bound ((hY.norm.pow_const (2:ℕ)).mul (profile_measurable S m.hs c C r D))
  filter_upwards [ae_time T,htan] with t ht htan'
  filter_upwards [round_support n,htan'] with x hx hy
  exact common_wedge_point S m hr hW he ht hx hy

theorem fixed_wedge (m : CommonMask S c C T D F) (hr : r ∈ Ioc 0 1)
    (hW : Charge W) (he : raw (ρ*W) = S.law)
    {Y : Amb n → Amb n} (hY : Measurable Y) (htan : ∀ᵐ x ∂round n, ⟪Y x,x⟫_ℝ = 0) :
    spatial (round n) T (transverse (fun _ => Y) r ρ A W F) ≤
      2*spatial (round n) T (projectedMass hn (fun _ => Y) r ρ A W F) +
      ENNReal.ofReal (errorProfile (restrictedCoeff D C) s r*residence c C)*
        (∫⁻ x, ENNReal.ofReal (‖Y x‖^2) ∂round n) := by
  have hy : Measurable (Function.uncurry (fun _ : ℝ => Y)) := hY.comp measurable_snd
  exact (common_wedge S m hr hW he hy (ae_of_all _ (fun _ => htan))).trans
    (add_le_add le_rfl (common_volume_error S m hr hY))

end YauGap.Comparison
