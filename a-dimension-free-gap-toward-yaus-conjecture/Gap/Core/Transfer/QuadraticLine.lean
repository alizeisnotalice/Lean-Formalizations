module
public import Gap.Core.Transfer.Directions

/-! # The unnormalized wedge density is a continuous quadratic form -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat InnerProductSpace TensorProduct
variable {l Q d : ℝ} {x a : Amb n}

theorem quad_axis (z : RoundBivector n) (A : Amb n → End n) (y : Amb n) :
    ‖z‖^2 * projectedLineGap n A (‖z‖⁻¹ • z) y = roundBivectorStressQuad n A y z := by
  by_cases hz : z = 0
  · simp [hz,roundBivectorStressQuad,lineTensor]
  have h₀ := norm_ne_zero_iff.mpr hz
  let B := bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • y) (complement A y)
  have hs : lineTensor (‖z‖⁻¹ • z) = ‖z‖⁻¹ • ‖z‖⁻¹ • lineTensor z := by
    rw [lineTensor,smul_tmul,tmul_smul,tmul_smul,lineTensor]
  change ‖z‖^2*(1 - ⟪lineTensor (‖z‖⁻¹ • z),B⟫_ℝ) = ‖z‖^2 - ⟪lineTensor z,B⟫_ℝ
  rw [hs,real_inner_smul_left _ B _,real_inner_smul_left _ B _,mul_sub,mul_one]
  congr 1
  field_simp

def wedgeDensity (n : ℕ) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w : Amb n → ℝ) (x a : Amb n) :=
  ∫ y, kernel n l x y * w y *
    roundBivectorStressQuad n A y (sphereBivector n x a) ∂weighted ρ

theorem wedgeCost_eq (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0) :
    wedgeCost n l ρ A w x a = wedgeDensity n l ρ A w x a := by
  rw [wedgeCost,← sphereBivector_norm_sq_tangent hn hx ha,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only [axis]
  rw [mul_left_comm,quad_axis]

theorem weighted_param (h : SmoothPair ρ A) :
    Smoothing.CompactParam (weighted ρ) (fun x => x) := by
  refine ⟨aestronglyMeasurable_id,Metric.sphere 0 (Real.sqrt n),isCompact_sphere _ _,?_⟩
  filter_upwards [h.2.2.1.2.1] with x hx
  exact mem_sphere_zero_iff_norm.mpr hx

theorem cont_normalCost (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hw : Continuous w) : Continuous (normalCost n l ρ A w) := by
  let _ := h.2.2.1.1
  exact (weighted_param h).continuous_integral
    (f := fun x y => kernel n l x y * w y * roundNormalTraceAngle n A x y)
    (((kernel_smooth hn hl).continuous.mul (hw.comp continuous_snd)).mul
      (roundNormalTraceAngle_continuous h.2.1.continuous))

theorem cont_wedgeDensity (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hw : Continuous w) {Y : Amb n → Amb n} (hY : Continuous Y) :
    Continuous (fun x => wedgeDensity n l ρ A w x (Y x)) := by
  let _ := h.2.2.1.1
  let Z := fun x => sphereBivector n x (Y x)
  have hZ : Continuous Z := sphereBivector_continuous continuous_id hY
  have hLine : Continuous (fun x => lineTensor (Z x)) :=
    ((TensorProduct.mkL ℝ (RoundBivector n) (RoundBivector n)).continuous.comp hZ).clm_apply hZ
  have hR : Continuous (fun y : Amb n => (Real.sqrt (n : ℝ))⁻¹ • y) :=
    continuous_id.const_smul ((Real.sqrt (n : ℝ))⁻¹ : ℝ)
  have hB := continuous_bivectorTensor (Heat.basis n) hR (continuous_complement h.2.1.continuous)
  have hQ : Continuous (fun p : Amb n × Amb n => roundBivectorStressQuad n A p.2 (Z p.1)) :=
    ((hZ.norm.pow 2).comp continuous_fst).sub
      ((hLine.comp continuous_fst).inner (hB.comp continuous_snd))
  exact (weighted_param h).continuous_integral
    (f := fun x y => kernel n l x y * w y * roundBivectorStressQuad n A y (Z x))
    (((kernel_smooth hn hl).continuous.mul (hw.comp continuous_snd)).mul hQ)

end YauGap.Transfer
