module

public import Gap.Endpoint.FourthProductContinuity
public import Gap.Core.Mixed.Exterior

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Mixed InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace

variable {n : ℕ}

/-- The ordered array of the genuine wedge of two round one-forms. -/
def wedgeComponents (u v : Amb n) : TensorCoordinates n :=
  Mixed.alternation ((innerSL ℝ u).smulRight v)

theorem wedgeComponents_norm_le (u v : Amb n) :
    ‖wedgeComponents u v‖ ≤ 2*‖u‖*‖v‖ := by
  let T := (innerSL ℝ u).smulRight v
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hs : ‖wedgeComponents u v‖^2 ≤ 4*hsSq T := by
    rw [hsSq,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    let f (i j : Fin (n+2)) := ⟪b j,T (b i)⟫_ℝ
    change (∑ i,∑ j,(f i j-f j i)^2) ≤ 4*(∑ i,∑ j,(f i j)^2)
    calc
      _ ≤ ∑ i,∑ j,2*((f i j)^2+(f j i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        nlinarith only [sq_nonneg (f i j+f j i)]
      _ = _ := by
        simp_rw [mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
        rw [show (∑ i,∑ j,(f j i)^2) = (∑ i,∑ j,(f i j)^2) from Finset.sum_comm]
        ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [show (2*‖u‖*‖v‖)^2=4*hsSq T by rw [rank_one_hs_sq]; ring]
  exact hs

theorem wedgeComponents_add_left (u v w : Amb n) :
    wedgeComponents (u+v) w = wedgeComponents u w+wedgeComponents v w := by
  unfold wedgeComponents
  rw [← map_add]
  congr 1
  ext1 x
  change ⟪u+v,x⟫_ℝ • w = ⟪u,x⟫_ℝ • w+⟪v,x⟫_ℝ • w
  rw [inner_add_left,add_smul]

theorem wedgeComponents_add_right (u v w : Amb n) :
    wedgeComponents u (v+w) = wedgeComponents u v+wedgeComponents u w := by
  unfold wedgeComponents
  rw [← map_add]
  congr 1
  ext1 x
  change ⟪u,x⟫_ℝ • (v+w) = ⟪u,x⟫_ℝ • v+⟪u,x⟫_ℝ • w
  exact smul_add _ _ _

theorem continuous_wedgeComponents : Continuous (Function.uncurry (wedgeComponents (n := n))) := by
  have h : Continuous (fun p : Amb n × Amb n => (innerSL ℝ p.1).smulRight p.2) :=
    ((StrongDual.smulRightL ℝ (Amb n) (Amb n)).continuous.comp
      ((innerSL ℝ).continuous.comp continuous_fst)).clm_apply continuous_snd
  exact Mixed.alternation.continuous_of_finiteDimensional.comp h

theorem wedgeComponents_memLp {u v : Amb n → Amb n}
    (hu : MemLp u 4 (round n)) (hv : MemLp v 4 (round n)) :
    MemLp (fun x => wedgeComponents (u x) (v x)) 2 (round n) := by
  refine MemLp.of_bilin wedgeComponents 2 hu hv continuous_wedgeComponents
    (Eventually.of_forall fun x => ?_)
  exact_mod_cast wedgeComponents_norm_le (u x) (v x)

theorem wedgeComponents_sq_integral_le {u v : Amb n → Amb n} (hu : MemLp u 4 (round n))
    (hv : MemLp v 4 (round n)) :
    (∫ x,‖wedgeComponents (u x) (v x)‖^2 ∂round n) ≤
      4*Real.sqrt (∫ x,‖u x‖^4 ∂round n)*Real.sqrt (∫ x,‖v x‖^4 ∂round n) := by
  let μ := round n
  let F x := ‖u x‖^2
  let G x := ‖v x‖^2
  have hF : MemLp F 2 μ := (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.norm.pow 2)).mpr
    ((hu.integrable_norm_pow (p := 4) (by norm_num)).congr
      (Eventually.of_forall fun x => by change ‖u x‖^4=F x^2; unfold F; ring))
  have hG : MemLp G 2 μ := (memLp_two_iff_integrable_sq (hv.aestronglyMeasurable.norm.pow 2)).mpr
    ((hv.integrable_norm_pow (p := 4) (by norm_num)).congr
      (Eventually.of_forall fun x => by change ‖v x‖^4=G x^2; unfold G; ring))
  have hDom : (∫ x,‖wedgeComponents (u x) (v x)‖^2 ∂μ) ≤ 4*∫ x,F x*G x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono ((wedgeComponents_memLp hu hv).integrable_norm_pow (by norm_num))
      ((hF.integrable_mul hG).const_mul 4)
    intro x
    change ‖wedgeComponents (u x) (v x)‖^2 ≤ 4*(F x*G x)
    exact (pow_le_pow_left₀ (norm_nonneg _) (wedgeComponents_norm_le (u x) (v x)) 2).trans_eq
      (by unfold F G; ring)
  have hc := integral_abs_mul_le_sqrt_mul_sqrt hF hG
  have hF₀ (x : Amb n) : 0 ≤ F x := sq_nonneg _
  have hG₀ (x : Amb n) : 0 ≤ G x := sq_nonneg _
  have hc' : (∫ x,F x*G x ∂μ) ≤ Real.sqrt (∫ x,‖u x‖^4 ∂μ)*Real.sqrt (∫ x,‖v x‖^4 ∂μ) := by
    simpa only [abs_of_nonneg (hF₀ _),abs_of_nonneg (hG₀ _),F,G,← pow_mul, Nat.reduceMul] using hc
  exact hDom.trans ((mul_le_mul_of_nonneg_left hc' (by norm_num)).trans_eq (by ring))

/-- The exact antisymmetric derivative of a smooth product one-form
contains only the wedge of the two first derivatives. -/
theorem round_exterior_product_pointwise (hn : 0 < n)
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Mixed.alternation (covD (fun y => f y • gradS g y) x) =
      wedgeComponents (gradS f x) (gradS g x) := by
  have hp : proj x (gradS g x)=gradS g x := proj_idempotent hn hx _
  rw [round_covariant_derivative_multiplier hf (contDiff_gradS hg),hp,map_add,map_smul]
  have hzero : Mixed.alternation (covD (gradS g) x) = 0 := by
    ext ⟨i,j⟩
    let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    change ⟪b j,hessS g x (b i)⟫_ℝ-⟪b i,hessS g x (b j)⟫_ℝ = 0
    rw [real_inner_comm _ (b j),hessS_symmetric hn hx hg,sub_self]
  rw [hzero,smul_zero,add_zero]
  rfl

end YauGap.Endpoint
