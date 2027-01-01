module
public import Gap.Core.Transfer.Multiplier

/-! # Hilbert-valued multiplier with no factor for the number of coordinates -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] {V : Amb n → E}

def component (b : OrthonormalBasis ι ℝ E) (V : Amb n → E) (j : ι) (x : Amb n) : ℝ :=
  ⟪b j, V x⟫_ℝ

def vectorE (b : OrthonormalBasis ι ℝ E) (V : Amb n → E) :=
  ∑ j, volE (component b V j)

theorem smooth_component (b : OrthonormalBasis ι ℝ E)
    (hV : ContDiff ℝ ∞ V) (j : ι) : ContDiff ℝ ∞ (component b V j) :=
  (contDiff_const (c := b j)).inner ℝ hV

theorem sum_weighted {μ : Measure (Amb n)} {A : Amb n → End n} (h : IsStress μ A)
    (b : OrthonormalBasis ι ℝ E) (hV : ContDiff ℝ ∞ V) (hf : Continuous f) :
    (∑ j, ∫ x, f x*(component b V j x)^2 ∂μ) = ∫ x, f x*‖V x‖^2 ∂μ := by
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    rw [← Finset.mul_sum]
    exact congrArg (fun s : ℝ => f x*s) (b.sum_sq_inner_right (V x))
  · exact fun j _ => h.integrable (hf.mul ((smooth_component b hV j).continuous.pow 2))

theorem Marker.vector (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hm : Marker ρ s F G) (hF : Bounded M F) (b : OrthonormalBasis ι ℝ E)
    (hV : ContDiff ℝ ∞ V) :
    (∫ x, (F x)^2*‖V x‖^2 ∂weighted ρ) +
      s*(∫ x, ‖gradS F x‖^2*‖V x‖^2 ∂round n) ≤
      (∫ x, (G x)^2*‖V x‖^2 ∂weighted ρ) + 4*s*M^2*vectorE b V := by
  have hf : Continuous (fun x => (F x)^2) := hm.smooth.continuous.pow 2
  have hg : Continuous (fun x => (G x)^2) := hm.source.continuous.pow 2
  have hd : Continuous (fun x => ‖gradS F x‖^2) := (contDiff_gradS hm.smooth).continuous.norm.pow 2
  rw [← sum_weighted h.2.2.1 b hV hf,← sum_weighted h.2.2.1 b hV hg,
    ← sum_weighted (isotropic_round_stress hn) b hV hd,vectorE,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => hm.scalar hn h hs hF (smooth_component b hV j)

theorem Marker.multiplier (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hm : Marker ρ s F G) (hF : Bounded M F) (b : OrthonormalBasis ι ℝ E)
    (hV : ContDiff ℝ ∞ V) (hW : ∀ᵐ x ∂weighted ρ, (G x)^2 ≤ M*W x)
    (hw : Integrable (fun x => W x*‖V x‖^2) (weighted ρ)) :
    (∫ x, (F x)^2*‖V x‖^2 ∂weighted ρ) +
      s*(∫ x, ‖gradS F x‖^2*‖V x‖^2 ∂round n) ≤
      M*(∫ x, W x*‖V x‖^2 ∂weighted ρ) + 4*s*M^2*vectorE b V := by
  refine (hm.vector hn h hs hF b hV).trans (add_le_add ?_ le_rfl)
  rw [← integral_const_mul]
  apply integral_mono_ae (h.2.2.1.integrable
    ((hm.source.continuous.pow 2).mul (hV.continuous.norm.pow 2))) (hw.const_mul _)
  filter_upwards [hW] with x hx
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

end YauGap.Transfer
