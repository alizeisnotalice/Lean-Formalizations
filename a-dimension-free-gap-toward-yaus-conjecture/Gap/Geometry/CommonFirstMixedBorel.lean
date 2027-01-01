module

public import Gap.Geometry.CommonWeightMixedBudget
public import Gap.Moving.LogDoubleAbsolute

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ENNReal InnerProductSpace ContDiff

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonProfileMask (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (t : ℝ) (x : Amb n) :=
  h (scalePrimitive X.scale t x/s)

def commonProfileDerivative (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (t : ℝ) (x : Amb n) :=
  (deriv h (scalePrimitive X.scale t x/s)/s) • scalePrimitiveGradient X.scale t x

def commonProfileJet (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (t : ℝ) (x : Amb n) :=
  commonProfileMask X h t x • Transport.commonGradient X x+X.weight x • commonProfileDerivative X h t x

def commonProfileTimeDerivative (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (t : ℝ) (x : Amb n) :=
  (deriv h (scalePrimitive X.scale t x/s)/s)*movingPrimitiveEnergy A X.scale t x

def commonProfileWeightError (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (t : ℝ) (x : Amb n) :=
  commonProfileMask X h t x*⟪A x (Transport.commonGradient X x),commonRetainedPrimitiveGradient X t x⟫_ℝ

set_option maxHeartbeats 1300000 in
theorem common_first_mixed_borel (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) (T : ℝ) (hTU : 2*T ≤ X.U)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∃ f g : ℝ × Amb n → ℝ, Measurable f ∧ Measurable g ∧
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, f (t,x) = commonProfileWeightError X h t x) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, g (t,x) =
        movingProfilePrimitiveError A X.scale h s (commonRetainedPrimitiveGradient X) t x) := by
  let P (q : ℝ × Amb n) := (scalePrimitive X.scale q.1 q.2/s,
    s • (if q.1 ≤ X.U then s⁻¹ • scalePrimitiveGradient X.scale q.1 q.2 else 0))
  have hP : Measurable P := (common_primitive_borel X hs).1.prodMk
    ((common_primitive_borel X hs).2.const_smul s)
  obtain ⟨Q,hQ,hQE⟩ := common_retained_primitive_borel X hs T
  let D := Transport.commonGradient X
  have hd : AEMeasurable D (weighted ρ) := (commonGradient_integrable X hs.le).aemeasurable
  let D₀ := hd.mk D
  have hAction : Continuous (fun q : End n × Amb n => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hA : Measurable (fun q : ℝ × Amb n => A q.2) := pair.2.1.continuous.measurable.comp measurable_snd
  let H (q : ℝ × Amb n) := h (P q).1
  let F (q : ℝ × Amb n) := A q.2 (P q).2
  let K (q : ℝ × Amb n) := A q.2 (D₀ q.2)
  have hH : Measurable H := hh.continuous.measurable.comp hP.fst
  have hF : Measurable F := hAction.measurable.comp (hA.prodMk hP.snd)
  have hK : Measurable K := hAction.measurable.comp (hA.prodMk (hd.measurable_mk.comp measurable_snd))
  let f q := H q*⟪K q,Q q⟫_ℝ
  let g q := (deriv h (P q).1/s)*(⟪F q,Q q⟫_ℝ-⟪F q,(P q).2⟫_ℝ)
  have hf : Measurable f := hH.mul (hK.inner hQ)
  have hg : Measurable g := (((measurable_deriv h).comp hP.fst).div_const _).mul
    ((hF.inner hQ).sub (hF.inner hP.snd))
  refine ⟨f,g,hf,hg,?_,?_⟩
  · intro t ht
    filter_upwards [hd.ae_eq_mk] with x hx
    change D x = D₀ x at hx
    change h (scalePrimitive X.scale t x/s)*⟪A x (D₀ x),Q (t,x)⟫_ℝ = _
    rw [← hx,hQE t ht x]
    rfl
  · intro t ht x
    have hTU' : t ≤ X.U := by linarith only [hTU,ht.1,ht.2]
    have hPE : P (t,x) = (scalePrimitive X.scale t x/s,scalePrimitiveGradient X.scale t x) := by
      dsimp only [P]
      rw [ite_eq_left hTU',smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    unfold g F movingProfilePrimitiveError
    rw [hPE,hQE t ht x]

end YauGap.Geometry
