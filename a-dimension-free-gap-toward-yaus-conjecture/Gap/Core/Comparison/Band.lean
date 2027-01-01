module
public import Gap.Core.Comparison.Difference
public import Gap.Moving.ActualMovingBudget

/-! # Data of the one-weight comparison on an arbitrary compact central band -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal

/-- Parameters and solutions of the actual obstacle problem. No heat bounds are inputs. -/
structure Band (hn : 0 < n) (h : SmoothPair ρ A) (s ε b M c C T : ℝ) where
  p : RoundDensityBounds ρ
  hs : 0 < s
  hε : 0 < ε
  hb : 0 ≤ b
  hM : 0 ≤ M
  u : RoundDomain n
  q : RoundDomain n
  hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M
  hq₀ : weightedH2Value p q ≠ 0
  hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0
  hc : 0 < c
  hcc : c ≤ C
  hT : 0 < T
  hTU : 2*T ≤ ε^2/32
  hsmall : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1

variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}
  (B : Band hn h s ε b M c C T)

def Band.scale := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn B.p h B.hε b B.u B.q)
def Band.law := obstacleMeasure (weighted ρ) b (weightedH2Value B.p B.u)
def Band.central (t : ℝ) := centralBand c C s B.scale t

include B in
theorem Band.Cpos : 0 < C := B.hc.trans_le B.hcc

include B in
theorem Band.small {t : ℝ} (ht : t ∈ Ioc 0 T) :
    2*t ≤ ε^2/32 ∧ C*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1 :=
  ⟨(mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2)).trans B.hTU,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (by have := B.Cpos; positivity)).trans B.hsmall⟩

theorem Band.measurable_central {t : ℝ} (ht : t ∈ Ioc 0 T) : MeasurableSet (B.central t) := by
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Amb n)) (r := Real.sqrt n)).mpr
    (Real.sqrt_nonneg _)
  have hx' := mem_sphere_zero_iff_norm.mp hx
  have hv : Measurable (B.scale t) :=
    (actual_spatial_moving_scale hn B.p h B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu ht.1
      (by linarith only [(B.small ht).1,ht.1]) hx').2.2.1.continuous.measurable
  exact (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)

end YauGap.Comparison
