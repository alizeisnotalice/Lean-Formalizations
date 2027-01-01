module
public import Gap.Core.Transport.Normalization
public import Gap.Core.Transport.Density

/-! # Integrated physical source and its Bochner transform -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v : ℝ × Amb n → E} {Y : ℝ → Amb n → E}

def projected (s r T : ℝ) (ρ : Amb n → ℝ) (Y : ℝ → Amb n → E) (x : Amb n) :=
  s⁻¹ • ∫ t, integrateHeat (r*t) (weighted ρ) (Y t) x ∂logTime T

def Represents (S : CommonPhysicalSources hn p h s ι) (c C T : ℝ)
    (Y : ℝ → Amb n → E) (v : ℝ × Amb n → E) : Prop :=
  ∀ᵐ t ∂logTime T, Y t =ᵐ[weighted ρ] supportedSource S c C t (fun y => v (t,y))

theorem heat_congr {σ : Measure (Amb n)} {f g : Amb n → E}
    (hfg : f =ᵐ[σ] g) (u : ℝ) (x : Amb n) :
    integrateHeat u σ f x = integrateHeat u σ g x := by
  apply integral_congr_ae
  filter_upwards with l
  exact integral_congr_ae (hfg.mono fun y hy => by simp only [hy])

include B in
theorem actual_ae (hr : r ∈ Ioc 0 1) (hv : StronglyMeasurable v)
    (hi : (∫⁻ q, ‖v q‖ₑ^2 ∂(logTime T).prod S.law) ≠ ⊤)
    (hy : Represents S c C T Y v) :
    ∀ᵐ x ∂S.law, ∀ᵐ t ∂logTime T,
      integrateHeat (r*t) (weighted ρ) (Y t) x =
        Schur.transform S.law (localKernel s c C r S.scale t) (fun y => v (t,y)) x := by
  let : IsFiniteMeasure S.law := law_finite S B.hs.le
  have hB := summed_schur B hr
  filter_upwards [law_support S,hB.abs_integrable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hv hi]
    with x hx hf
  have hm : Measurable (fun q => summedKernel s c C r S.scale x q * ‖v q‖ₑ) := (measurable_at hB.meas x).mul hv.eNorm
  unfold Schur.action at hf
  rw [lintegral_prod _ hm.aemeasurable] at hf
  filter_upwards [hy,ae_lt_top hm.lintegral_prod_right' hf.ne] with t ht hfin
  rw [heat_congr ht]
  exact convert_at S B.hs c C r t hx (hv.comp_measurable (measurable_const.prodMk measurable_id)) hfin

include B in
theorem projected_eq (hr : r ∈ Ioc 0 1) (hv : StronglyMeasurable v)
    (hi : (∫⁻ q, ‖v q‖ₑ^2 ∂(logTime T).prod S.law) ≠ ⊤)
    (hy : Represents S c C T Y v) :
    ∀ᵐ x ∂S.law, Integrable (fun t => integrateHeat (r*t) (weighted ρ) (Y t) x) (logTime T) ∧
      projected s r T ρ Y x =
        s⁻¹ • Schur.transform ((logTime T).prod S.law) (summedKernel s c C r S.scale) v x := by
  let : IsFiniteMeasure S.law := law_finite S B.hs.le
  have hB := summed_schur B hr
  filter_upwards [actual_ae B hr hv hi hy,
    hB.product_integral ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hv hi] with x hx hi'
  refine ⟨hi'.1.congr (EventuallyEq.symm hx),?_⟩
  unfold projected
  rw [hi'.2]
  exact congrArg (fun z : E => s⁻¹ • z) (integral_congr_ae hx)

include B in
theorem summed_square (hr : r ∈ Ioc 0 1) (hv : StronglyMeasurable v)
    (hi : (∫⁻ q, ‖v q‖ₑ^2 ∂(logTime T).prod S.law) ≠ ⊤)
    (hy : Represents S c C T Y v) :
    (∫⁻ x, ‖projected s r T ρ Y x‖ₑ^2 ∂S.law) ≤
      ENNReal.ofReal (transportConstant C*residence c C*r^(2*gainExponent)) *
      (∫⁻ q, ‖v q‖ₑ^2 ∂(logTime T).prod S.law) := by
  let : IsFiniteMeasure S.law := law_finite S B.hs.le
  refine le_trans ?_ (normalize_bound (B.hc.trans_le B.hcc) B.hs hr.1
    (residence_nonneg B.hc B.hcc) ((summed_schur B hr).square hv))
  apply lintegral_mono_ae
  filter_upwards [projected_eq B hr hv hi hy] with x hx
  rw [hx.2]

end YauGap.Transport
