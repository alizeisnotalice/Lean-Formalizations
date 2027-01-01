module
public import Gap.Core.Mixed.Quantitative

/-! # The closed exterior differential on the physical sphere -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

abbrev Form (n : ℕ) := Lp (Amb n) 2 (round n)
abbrev Two (n : ℕ) := Lp (TensorCoordinates n) 2 (round n)

/-- Both orders of each pair are kept in the array. -/
def alternation : End n →ₗ[ℝ] TensorCoordinates n where
  toFun T := WithLp.toLp _ fun ij =>
    let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    ⟪b ij.2, T (b ij.1)⟫_ℝ - ⟪b ij.1, T (b ij.2)⟫_ℝ
  map_add' S T := by ext ⟨i,j⟩; simp [inner_add_right]; ring
  map_smul' c T := by ext ⟨i,j⟩; simp [real_inner_smul_right,mul_sub]

theorem alternation_norm (T : End n) :
    (1/2 : ℝ) * ‖alternation T‖^2 = Hodge.alternatingNormSquared T := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_prod_type]
  unfold Hodge.alternatingNormSquared
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [RCLike.inner_apply, RCLike.conj_to_real]
  change (_ - _) * (_ - _) = (_ - _)^2
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change (⟪b j,T (b i)⟫_ℝ - ⟪b i,T (b j)⟫_ℝ) * (⟪b j,T (b i)⟫_ℝ - ⟪b i,T (b j)⟫_ℝ) =
    (⟪b i,T (b j)⟫_ℝ - ⟪b j,T (b i)⟫_ℝ)^2
  ring

def classOf {α : Amb n → Amb n} (hα : ContDiff ℝ ∞ α) : Form n :=
  (Moving.memLp_roundSupport (round_support n) hα.continuous).toLp α

def dClass {α : Amb n → Amb n} (hα : ContDiff ℝ ∞ α) : Two n :=
  (Moving.memLp_roundSupport (round_support n)
    (alternation.continuous_of_finiteDimensional.comp (contDiff_covD hα).continuous)).toLp _

theorem classOf_ae (hα : ContDiff ℝ ∞ α) : classOf hα =ᵐ[round n] α :=
  MemLp.coeFn_toLp _

def dNorm (d : Two n) : ℝ := Real.sqrt ((1/2 : ℝ)*‖d‖^2)

theorem dClass_norm (hα : ContDiff ℝ ∞ α) : dNorm (dClass hα) = Real.sqrt (curlSq α) := by
  have he : dClass hα =ᵐ[round n] fun x => alternation (covD α x) := MemLp.coeFn_toLp _
  rw [dNorm,curlSq,lp_norm_sq_eq_of_ae _ _ he,← integral_const_mul]
  exact congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun x => alternation_norm _))

/-- Graph closure in the two volume L² spaces. The stress and all scales are
absent from the domain, and the derivative is the antisymmetric derivative. -/
def Exterior (q : Form n) (d : Two n) : Prop :=
  ∃ β : ℕ → Amb n → Amb n, ∃ hs : ∀ j, ContDiff ℝ ∞ (β j),
    (∀ j, Tangent (β j)) ∧ Tendsto (fun j => classOf (hs j)) atTop (𝓝 q) ∧
      Tendsto (fun j => dClass (hs j)) atTop (𝓝 d)

theorem smooth_exterior (hα : ContDiff ℝ ∞ α) (ht : Tangent α) :
    Exterior (classOf hα) (dClass hα) :=
  ⟨fun _ => α, fun _ => hα, fun _ => ht, tendsto_const_nhds,tendsto_const_nhds⟩

end YauGap.Mixed
