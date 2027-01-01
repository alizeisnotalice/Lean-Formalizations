module
public import Gap.Core.Transport.Representative
public import Gap.Moving.MovingBivector

/-! # The inverse-weight convention for common quartic sources -/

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

def vanishes (S : CommonPhysicalSources hn p h s ι) (T : ℝ) (Y : ℝ → Amb n → E) :=
  ∀ᵐ t ∂logTime T, ∀ᵐ y ∂weighted ρ, S.weight y = 0 → Y t y = 0

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem cost_real (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s) (hY : vanishes S T Y) :
    sourceCost S T Y = ∫⁻ t, ∫⁻ y, ENNReal.ofReal (‖Y t y‖^2 / S.weight y) ∂weighted ρ ∂logTime T := by
  apply lintegral_congr_ae
  filter_upwards [hY] with t ht
  apply lintegral_congr_ae
  filter_upwards [ht] with y hy
  rcases ((S.weight_bounded hs.le).1 y).eq_or_lt with hw | hw
  · simp [hy hw.symm,hw.symm]
  rw [ENNReal.ofReal_div_of_pos hw,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

def commonGradient (S : CommonPhysicalSources hn p h s ι) (x : Amb n) :=
  ∑ i ∈ S.indices, S.c i • obstacleWeightedGrad (S.component i).b p (S.component i).u x

theorem commonGradient_zero (S : CommonPhysicalSources hn p h s ι) {x : Amb n}
    (hw : S.weight x = 0) : commonGradient S x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hp : S.c i * (S.component i).weight x ≤ S.weight x :=
    Finset.single_le_sum (f := fun j => S.c j * (S.component j).weight x)
      (fun j hj => mul_nonneg (S.positive j hj).le (obstacleWeight_nonneg _ _ _)) hi
  have hz : (S.component i).weight x = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (hp.trans_eq hw) (S.positive i hi)) (obstacleWeight_nonneg _ _ _)
  unfold CommonObstacle.weight obstacleWeight at hz
  have he : max (weightedH2Value p (S.component i).u x - (S.component i).b) 0 = 0 :=
    by simpa using hz
  simp [obstacleWeightedGrad,he]

open scoped TensorProduct
def cutDerivative (S : CommonPhysicalSources hn p h s ι) (ψ : ℝ → Amb n → ℝ)
    (dψ : ℝ → Amb n → Amb n) (t : ℝ) (x : Amb n) :=
  ψ t x • commonGradient S x + S.weight x • dψ t x

def bivectorSource (S : CommonPhysicalSources hn p h s ι) (ψ : ℝ → Amb n → ℝ)
    (dψ : ℝ → Amb n → Amb n) (t : ℝ) (x : Amb n) : Amb n ⊗[ℝ] Amb n :=
  sphereBivectorCLM n x (A x (cutDerivative S ψ dψ t x))

theorem bivector_zero (S : CommonPhysicalSources hn p h s ι) (ψ : ℝ → Amb n → ℝ)
    (dψ : ℝ → Amb n → Amb n) (T : ℝ) :
    vanishes S T (bivectorSource S ψ dψ) := by
  filter_upwards with t
  filter_upwards with y
  intro hw
  unfold bivectorSource cutDerivative
  rw [commonGradient_zero S hw,hw,smul_zero,zero_smul,zero_add,map_zero,map_zero]

end YauGap.Transport
