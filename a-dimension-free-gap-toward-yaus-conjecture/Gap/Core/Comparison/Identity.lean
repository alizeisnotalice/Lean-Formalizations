module
public import Gap.Core.Comparison.Joint

/-! # Exact identification with angularI and angularIHat for bounded Borel data -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Metric InnerProductSpace
open scoped ENNReal

theorem onAngles_pair (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (l : ℝ)
    (hf : Charge f) (hw : Charge w) {D : Test n} (hD : Observable D) :
    pair hn l (ρ*f) (ρ*w) D = ENNReal.ofReal (onAngles hn l ρ f w D) := by
  rw [pair_sphere hn l ((rho_charge p h).mul hf) ((rho_charge p h).mul hw) hD]
  congr 1
  let S := sphere (0 : Amb n) 1
  let L := roundRotationHeatLaw n hn
  let μ := L.law l
  let omegaS := Rotation.sphericalProbability (Amb n)
  let ρ₀ : S → ℝ := ρ ∘ radial n
  have hρm : Measurable ρ₀ := (h.1.continuous.comp (continuous_radial n)).measurable
  have hρ₀ (x : S) : 0 ≤ ρ₀ x := (h.2.2.2 (radial n x) (norm_radial x)).1.le
  change (∫ a, signedPair (ρ*f) (ρ*w) D (radial n a.1,a.2) ∂omegaS.prod μ) =
    ∫ a, f (radial n a.1)*w (radial n (L.roundRotation a.2 a.1))*D (radial n a.1) a.2
      ∂weightedRotationMeasure omegaS μ (fun g x => L.roundRotation g x) ρ₀
  rw [integral_weightedRotationMeasure omegaS μ _ ρ₀ hρm (roundRotation_measurable L) hρ₀]
  apply integral_congr_ae
  apply ae_of_all
  rintro ⟨x,g⟩
  have hx : (g : End n) (radial n x) = radial n (L.roundRotation g x) := by
    change (g : End n) (Real.sqrt n • x.val) = Real.sqrt n • (g : End n) x.val
    exact map_smul _ _ _
  simp only [signedPair,Pi.mul_apply,hx,ρ₀,Function.comp_def]
  ring

theorem actual_pair (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (l : ℝ)
    (hf : Charge f) (hw : Charge w) :
    pair hn l (ρ*f) (ρ*w) (tangentLoss A) =
      ENNReal.ofReal (RoundNormal.angularI n hn ρ A l (f ∘ radial n) (w ∘ radial n)) ∧
    pair hn l (ρ*f) (ρ*w) (exteriorLoss A) =
      ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A l (f ∘ radial n) (w ∘ radial n)) := by
  obtain ⟨h1,h2⟩ := onAngles_eq (F := f) (W := w) hn h l
  rw [onAngles_pair hn p h l hf hw (tangent_obs hn h),h1,
    onAngles_pair hn p h l hf hw (exterior_obs hn h),h2]
  exact ⟨rfl,rfl⟩

end YauGap.Comparison
