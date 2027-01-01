module

public import Gap.Moving.WeakKilling
public import Gap.Moving.ObstacleForcing
public import Gap.Angular.AngularIntegrals

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat

variable {n : ℕ}

/-- A Killing field realizing a prescribed unit tangent direction, with
uniform norm at every point of the same physical sphere. -/
theorem planeKilling_radius_direction (hn : 0 < n) {x v : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hv : ‖v‖ = 1) (hperp : ⟪x,v⟫_ℝ = 0) :
    let S := planeKilling ((n : ℝ)⁻¹ • x) v
    S x = v ∧ ∀ y : Amb n, ‖y‖ = Real.sqrt n → ‖S y‖ ≤ 1 := by
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hr₂ : r^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  let z := r⁻¹ • x
  have hz : ‖z‖ = 1 := by
    rw [show z = r⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hx]
    exact inv_mul_cancel₀ hr.ne'
  have hzx : ⟪z,v⟫_ℝ = 0 := by
    change ⟪r⁻¹ • x,v⟫_ℝ = 0
    rw [real_inner_smul_left, hperp, mul_zero]
  let S := planeKilling ((n : ℝ)⁻¹ • x) v
  refine ⟨?_, ?_⟩
  · change S x = v
    rw [show S x = planeKilling ((n : ℝ)⁻¹ • x) v x from rfl, planeKilling_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hx]
    change ((n : ℝ)⁻¹ * r^2) • v - ⟪v,x⟫_ℝ • ((n : ℝ)⁻¹ • x) = v
    rw [hr₂, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul,
      real_inner_comm x v, hperp, zero_smul, sub_zero]
  · intro y hy
    let α := ⟪z,y⟫_ℝ
    let β := ⟪v,y⟫_ℝ
    have hBessel : α^2+β^2 ≤ r^2 := by
      have hα : ⟪y,z⟫_ℝ = α := real_inner_comm _ _
      have hβ : ⟪y,v⟫_ℝ = β := real_inner_comm _ _
      have he := sq_nonneg ‖y - (α • z + β • v)‖
      rw [norm_sub_sq_real, norm_add_sq_real, norm_smul α z, norm_smul β v, hz,hv,
        mul_one,mul_one, Real.norm_eq_abs,Real.norm_eq_abs, sq_abs,sq_abs,
        real_inner_smul_left,real_inner_smul_right,hzx, mul_zero,mul_zero,mul_zero,add_zero,
        inner_add_right,real_inner_smul_right y z α,real_inner_smul_right y v β,
        hα,hβ,hy] at he
      change 0 ≤ r^2 - 2*(α*α+β*β) + (α^2+β^2) at he
      nlinarith only [he]
    have he : S y = r⁻¹ • (α • v - β • z) := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      change planeKilling ((n : ℝ)⁻¹ • x) v y = _
      rw [planeKilling_apply, real_inner_smul_left]
      change ((n : ℝ)⁻¹ * ⟪x,y⟫_ℝ) • v - β • ((n : ℝ)⁻¹ • x) =
        r⁻¹ • ((⟪r⁻¹ • x,y⟫_ℝ) • v - β • (r⁻¹ • x))
      rw [real_inner_smul_left, smul_sub, smul_smul, smul_smul, ← hr₂, ← inv_pow, pow_two]
      simp only [smul_smul]
      congr 2 <;> ring
    have hnorm : ‖α • v - β • z‖ ^ 2 = α^2+β^2 := by
      rw [norm_sub_sq_real,norm_smul,norm_smul,hv,hz,mul_one,mul_one,Real.norm_eq_abs,
        Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm z v,hzx,mul_zero,mul_zero,mul_zero,sub_zero]
    change ‖S y‖ ≤ _
    rw [he,norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul, div_le_iff₀ hr,
      one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) hr.le).mp (hnorm.trans_le hBessel)

/-- The Cauchy–Schwarz bound for an integrated directional score. -/
theorem integral_abs_le_sqrt_product {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H E f : X → ℝ} (hH : Integrable H μ) (hE : Integrable E μ)
    (hH₀ : 0 ≤ᵐ[μ] H) (hE₀ : 0 ≤ᵐ[μ] E) (hf : ∀ᵐ x ∂μ, f x ^ 2 ≤ H x * E x) :
    |∫ x, f x ∂μ| ≤ (Real.sqrt (∫ x, H x ∂μ)) * (Real.sqrt (∫ x, E x ∂μ)) := by
  let g := fun x => Real.sqrt (H x)
  let e := fun x => Real.sqrt (E x)
  have hgSq : (fun x => g x^2) =ᵐ[μ] H := hH₀.mono (fun _ hx => Real.sq_sqrt hx)
  have heSq : (fun x => e x^2) =ᵐ[μ] E := hE₀.mono (fun _ hx => Real.sq_sqrt hx)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hH.aestronglyMeasurable)).mpr (hH.congr hgSq.symm)
  have he : MemLp e 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable)).mpr (hE.congr heSq.symm)
  have hge : Integrable (fun x => g x * e x) μ := memLp_one_iff_integrable.mp (hg.mul he)
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x * e x := by
    filter_upwards [hf,hgSq,heSq] with x hx hgy hey
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rwa [sq_abs,mul_pow,hgy,hey]
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt hg he
  have hg₀ (x : X) : 0 ≤ g x := Real.sqrt_nonneg _
  have he₀ (x : X) : 0 ≤ e x := Real.sqrt_nonneg _
  simp only [abs_of_nonneg (hg₀ _), abs_of_nonneg (he₀ _)] at hcs
  rw [integral_congr_ae hgSq,integral_congr_ae heSq] at hcs
  exact (norm_integral_le_of_norm_le hge hb).trans hcs

end YauGap.Moving
