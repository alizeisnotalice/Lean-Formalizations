module

public import Gap.Selection.LpSquareRestriction
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology InnerProductSpace ENNReal

namespace YauGap.Selection

variable {X H E : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure X}

def scaleFirstComponent (a : ℝ) : WithLp 2 (H × E) →L[ℝ] WithLp 2 (H × E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H E).symm.toContinuousLinearMap.comp
    ((a • WithLp.fstL 2 ℝ H E).prod (WithLp.sndL 2 ℝ H E))

theorem scaleFirstComponent_apply (a : ℝ) (v : WithLp 2 (H × E)) :
    scaleFirstComponent a v = WithLp.toLp 2 (a • v.fst,v.snd) := rfl

theorem scaleFirstComponent_norm_le {a : ℝ} (ha : |a| ≤ 1) (v : WithLp 2 (H × E)) :
    ‖scaleFirstComponent a v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,scaleFirstComponent_apply]
  change ‖a • v.fst‖^2 + ‖v.snd‖^2 ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add_left (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ha) 2) _

def scaleFirstSquare (a : ℝ) : Lp (WithLp 2 (H × E)) 2 μ →L[ℝ] Lp (WithLp 2 (H × E)) 2 μ :=
  (scaleFirstComponent (H := H) (E := E) a).compLpL 2 μ

theorem scaleFirstSquare_ae (a : ℝ) (v : Lp (WithLp 2 (H × E)) 2 μ) :
    scaleFirstSquare a v =ᵐ[μ] fun x => scaleFirstComponent a (v x) :=
  (scaleFirstComponent (H := H) (E := E) a).coeFn_compLpL v

theorem scaleFirstSquare_restrict_le {a : ℝ} (ha : |a| ≤ 1) (S : Set X)
    (v : Lp (WithLp 2 (H × E)) 2 μ) :
    ‖squareRestrict S (scaleFirstSquare a v)‖ ≤ ‖squareRestrict S v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [squareRestrict_normSq,squareRestrict_normSq]
  have hI (w : Lp (WithLp 2 (H × E)) 2 μ) : Integrable (fun x => ‖w x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  apply integral_mono_ae (hI _).integrableOn (hI _).integrableOn
  filter_upwards [ae_restrict_of_ae (scaleFirstSquare_ae a v) (s := S)] with x hx
  change ‖scaleFirstSquare a v x‖^2 ≤ ‖v x‖^2
  rw [hx]
  exact pow_le_pow_left₀ (norm_nonneg _) (scaleFirstComponent_norm_le ha (v x)) 2

end YauGap.Selection
