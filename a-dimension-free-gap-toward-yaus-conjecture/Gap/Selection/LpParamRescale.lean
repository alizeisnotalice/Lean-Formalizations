module
public import Gap.Selection.LpFirstComponentScale

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Selection

variable {R X H E : Type*} [MeasurableSpace R] [MeasurableSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure X}

theorem scaleFirstSquare_affine (a : ℝ) (V : Lp (WithLp 2 (H × E)) 2 μ) :
    scaleFirstSquare a V = a • scaleFirstSquare 1 V + (1-a) • scaleFirstSquare 0 V := by
  let W := scaleFirstSquare 1 V
  let Z := scaleFirstSquare 0 V
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae a V,scaleFirstSquare_ae 1 V,scaleFirstSquare_ae 0 V,
    Lp.coeFn_add (a • W) ((1-a) • Z),Lp.coeFn_smul a W,Lp.coeFn_smul (1-a) Z] with x ha h₁ h₀ hsum hw hz
  change scaleFirstSquare a V x = (a • W+(1-a) • Z) x
  rw [ha,hsum]
  change scaleFirstComponent a (V x) = (a • W) x+((1-a) • Z) x
  rw [hw,hz]
  change scaleFirstComponent a (V x) = a • scaleFirstSquare 1 V x+(1-a) • scaleFirstSquare 0 V x
  rw [h₁,h₀,scaleFirstComponent_apply,scaleFirstComponent_apply,scaleFirstComponent_apply]
  apply (WithLp.equiv 2 _).injective
  change (a • (V x).fst,(V x).snd) =
    (a • ((1:ℝ) • (V x).fst)+(1-a) • ((0:ℝ) • (V x).fst),a • (V x).snd+(1-a) • (V x).snd)
  rw [one_smul,zero_smul,smul_zero,add_zero,← add_smul,show a+(1-a) = 1 by ring,one_smul]

theorem scaleFirstSquare_measurable [SecondCountableTopology (Lp (WithLp 2 (H × E)) 2 μ)]
    [MeasurableSpace (Lp (WithLp 2 (H × E)) 2 μ)]
    [BorelSpace (Lp (WithLp 2 (H × E)) 2 μ)]
    {a : R → ℝ} (ha : Measurable a) {V : R → Lp (WithLp 2 (H × E)) 2 μ} (hV : Measurable V) :
    Measurable (fun r => scaleFirstSquare (a r) (V r)) := by
  have he : (fun r => scaleFirstSquare (a r) (V r)) =
      fun r => a r • scaleFirstSquare 1 (V r)+(1-a r) • scaleFirstSquare 0 (V r) :=
    funext fun r => scaleFirstSquare_affine (a r) (V r)
  rw [he]
  exact (ha.smul ((scaleFirstSquare 1).continuous.measurable.comp hV)).add
    ((measurable_const.sub ha).smul ((scaleFirstSquare 0).continuous.measurable.comp hV))

end YauGap.Selection
