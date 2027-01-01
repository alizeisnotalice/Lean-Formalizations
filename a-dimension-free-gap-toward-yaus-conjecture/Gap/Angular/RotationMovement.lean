module

public import Gap.Angular.AngularIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

@[expose] public section

namespace YauGap

/-- The probability rotation law with its half-time convolution and actual
linear isometric action. -/
structure HalfTimeRotationLaw (Γ H : Type*) [Group Γ] [MeasurableSpace Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] where
  law : ℝ → Measure Γ
  rotation : Γ → H ≃ₗᵢ[ℝ] H
  measurableAction : Measurable (fun p : Γ × H ↦ rotation p.1 p.2)
  rotation_mul : ∀ a b x, rotation (a * b) x = rotation a (rotation b x)
  probability : ∀ t > 0, IsProbabilityMeasure (law t)
  halfTime : ∀ t > 0,
    law t = ((law (t/2)).prod (law (t/2))).map (fun p : Γ × Γ ↦ p.2 * p.1)

namespace HalfTimeRotationLaw

variable {Γ H : Type*} [Group Γ] [MeasurableSpace Γ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H]

variable (L : HalfTimeRotationLaw Γ H)

theorem measurable_rotate (v : H) : Measurable (fun g ↦ L.rotation g v) :=
  L.measurableAction.comp (measurable_id.prodMk measurable_const)

noncomputable def movementAt (ρ : H → ℝ) (t : ℝ) (x v : H) : ℝ :=
  ∫ g, ρ (L.rotation g x) * ‖L.rotation g v - v‖ ^ 2 ∂L.law t

theorem norm_move_le (g : Γ) {v : H} (hv : ‖v‖ = 1) :
    ‖L.rotation g v - v‖ ≤ 2 := by
  simpa only [LinearIsometryEquiv.norm_map, hv, one_add_one_eq_two] using
    norm_sub_le (L.rotation g v) v

variable [BorelSpace H] [SecondCountableTopology H]

private theorem integrable_displacement {μ : Measure Γ} [IsFiniteMeasure μ] {v : H}
    (hv : ‖v‖ = 1) :
    Integrable (fun g ↦ ‖L.rotation g v - v‖ ^ 2) μ := by
  have hmV : Measurable (fun g ↦ ‖L.rotation g v - v‖ ^ 2) :=
    ((L.measurable_rotate v).sub measurable_const).norm.pow_const (2 : ℕ)
  refine Integrable.of_bound hmV.aestronglyMeasurable 4 (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [L.norm_move_le g hv, norm_nonneg (L.rotation g v - v)]

private theorem integrable_density_move
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : H → ℝ} (hρ : Measurable ρ) (Λ : ℝ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρΛ : ∀ y, ρ y ≤ Λ)
    {r a : Ω → Γ} (hr : Measurable r) (ha : Measurable a)
    (x : H) {v : H} (hv : ‖v‖ = 1) :
    Integrable (fun o ↦ ρ (L.rotation (r o) x) * ‖L.rotation (a o) v - v‖^2) μ := by
  have hh : Measurable (fun o ↦ ρ (L.rotation (r o) x) * ‖L.rotation (a o) v - v‖^2) :=
    (hρ.comp ((L.measurable_rotate x).comp hr)).mul
      ((((L.measurable_rotate v).comp ha).sub measurable_const).norm.pow_const (2 : ℕ))
  refine Integrable.of_bound hh.aestronglyMeasurable (4 * Λ) (Eventually.of_forall fun o ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hρ0 _) (sq_nonneg _))]
  have hm := L.norm_move_le (a o) hv
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have hb := mul_le_mul (hρΛ (L.rotation (r o) x)) hsq (sq_nonneg _)
    ((hρ0 x).trans (hρΛ x))
  norm_num only [show (2 : ℝ)^2 = 4 by norm_num] at hb
  exact hb.trans_eq (mul_comm _ _)

variable [MeasurableMul₂ Γ]

/-- The half-time convolution estimate for one density-weighted movement row. -/
theorem movementAt_split {ρ : H → ℝ} (hρ : Measurable ρ) (Λ R K D U t : ℝ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρΛ : ∀ y, ρ y ≤ Λ)
    (ht : 0 < t)
    (hK : ∀ y, ‖y‖ = R → (∫ g, ρ (L.rotation g y) ∂L.law (t/2)) ≤ K)
    (hD : ∀ w, ‖w‖ = 1 → (∫ g, ‖L.rotation g w - w‖ ^ 2 ∂L.law (t/2)) ≤ D)
    (hU : ∀ y w, ‖y‖ = R → ‖w‖ = 1 → L.movementAt ρ (t/2) y w ≤ U)
    {x v : H} (hx : ‖x‖ = R) (hv : ‖v‖ = 1) :
    L.movementAt ρ t x v ≤ 5 * (K * D) + (5/4) * U := by
  let M := L.law (t/2)
  have : IsProbabilityMeasure M := L.probability (t/2) (by positivity)
  have hm : Measurable (fun p : Γ × Γ ↦ p.2 * p.1) := measurable_snd.mul measurable_fst
  let left : Γ × Γ → ℝ :=
    fun p ↦ ρ (L.rotation (p.2 * p.1) x) * ‖L.rotation p.1 v - v‖ ^ 2
  let right : Γ × Γ → ℝ :=
    fun p ↦ ρ (L.rotation (p.2 * p.1) x) * ‖L.rotation p.2 v - v‖ ^ 2
  have hli : Integrable left (M.prod M) :=
    L.integrable_density_move hρ Λ hρ0 hρΛ hm measurable_fst x hv
  have hri : Integrable right (M.prod M) :=
    L.integrable_density_move hρ Λ hρ0 hρΛ hm measurable_snd x hv
  have hbi := L.integrable_density_move (μ := M.prod M) hρ Λ hρ0 hρΛ hm hm x hv
  have hk0 : 0 ≤ K :=
    (integral_nonneg fun g ↦ hρ0 (L.rotation g x)).trans (hK x hx)
  have hXi := L.integrable_displacement (μ := M) hv
  have hleft : (∫ p, left p ∂M.prod M) ≤ K * D := by
    rw [integral_prod left hli]
    have hin : (∫ a, ∫ b, left (a,b) ∂M ∂M) ≤ ∫ a, K * ‖L.rotation a v - v‖^2 ∂M := by
      apply integral_mono_ae hli.integral_prod_left (hXi.const_mul K)
      filter_upwards [] with a
      simp only [left, L.rotation_mul, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hK (L.rotation a x) (by simpa using hx)) (sq_nonneg _)
    exact hin.trans (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hD v hv) hk0)
  have hright : (∫ p, right p ∂M.prod M) ≤ U := by
    rw [integral_prod right hri]
    have hin : (∫ a, ∫ b, right (a,b) ∂M ∂M) ≤ ∫ _, U ∂M := by
      apply integral_mono_ae hri.integral_prod_left (integrable_const U)
      filter_upwards [] with a
      simpa only [right, L.rotation_mul, M, movementAt] using
        hU (L.rotation a x) v (by simpa using hx) hv
    simpa using hin
  unfold movementAt
  rw [L.halfTime t ht, integral_map hm.aemeasurable]
  · have hb := integral_mono_ae hbi ((hli.const_mul 5).add (hri.const_mul (5/4))) (by
      filter_upwards [] with p
      change _ ≤ 5 * left p + (5/4) * right p
      have split :
          L.rotation (p.2 * p.1) v - v =
          L.rotation p.2 (L.rotation p.1 v - v) + (L.rotation p.2 v - v) := by
        rw [L.rotation_mul, map_sub]
        abel
      have htri : ‖L.rotation (p.2 * p.1) v - v‖ ≤
          ‖L.rotation p.1 v - v‖ + ‖L.rotation p.2 v - v‖ := by
        rw [split]
        simpa only [LinearIsometryEquiv.norm_map] using
          norm_add_le (L.rotation p.2 (L.rotation p.1 v - v)) (L.rotation p.2 v - v)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hY : ‖L.rotation (p.2 * p.1) v - v‖ ^ 2 ≤
          5 * ‖L.rotation p.1 v - v‖ ^ 2 + (5/4) * ‖L.rotation p.2 v - v‖ ^ 2 := by
        nlinarith only [hsq, sq_nonneg (2 * ‖L.rotation p.1 v - v‖ -
          (1/2) * ‖L.rotation p.2 v - v‖)]
      have hh := mul_le_mul_of_nonneg_left hY (hρ0 (L.rotation (p.2 * p.1) x))
      unfold left right
      nlinarith only [hh])
    change (∫ p, _ ∂M.prod M) ≤ (∫ p, 5 * left p + (5/4) * right p ∂M.prod M) at hb
    rw [integral_add (hli.const_mul 5) (hri.const_mul (5/4)), integral_const_mul, integral_const_mul]
      at hb
    linarith only [hb, hleft, hright]
  · exact ((hρ.comp (L.measurable_rotate x)).mul
      (((L.measurable_rotate v).sub measurable_const).norm.pow_const (2 : ℕ))).aestronglyMeasurable

/-- Density-weighted movement is of order `sqrt t`. Iteration removes the initial
bound involving the supremum of the unsmoothed density. -/
theorem movementAt_le {ρ : H → ℝ} (hρ : Measurable ρ) (Λ R K D T : ℝ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρΛ : ∀ y, ρ y ≤ Λ) (hK0 : 0 ≤ K) (hD0 : 0 ≤ D)
    (hK : ∀ t, 0 < t → t ≤ T → ∀ y, ‖y‖ = R →
      (∫ g, ρ (L.rotation g y) ∂L.law t) ≤ K / Real.sqrt t)
    (hD : ∀ t, 0 < t → t ≤ T → ∀ w, ‖w‖ = 1 →
      (∫ g, ‖L.rotation g w - w‖ ^ 2 ∂L.law t) ≤ D * t)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) {x v : H} (hx : ‖x‖ = R) (hv : ‖v‖ = 1) :
    L.movementAt ρ t x v ≤ 60 * K * D * Real.sqrt t := by
  have hΛ0 := (hρ0 x).trans (hρΛ x)
  have hiter (k : ℕ) :
      ∀ t, 0 < t → t ≤ T → ∀ x v, ‖x‖ = R → ‖v‖ = 1 →
        L.movementAt ρ t x v ≤ 60 * K * D * Real.sqrt t +
          Λ * D * t * (5/8 : ℝ)^k := by
    induction k with
    | zero =>
        intro t ht htT x v hx hv
        have : IsProbabilityMeasure (L.law t) := L.probability t ht
        have hXi := L.integrable_displacement (μ := L.law t) hv
        have hb := integral_mono_ae
          (L.integrable_density_move hρ Λ hρ0 hρΛ measurable_id measurable_id x hv)
          (hXi.const_mul Λ) (Eventually.of_forall fun g ↦
            mul_le_mul_of_nonneg_right (hρΛ (L.rotation g x)) (sq_nonneg _))
        rw [integral_const_mul] at hb
        unfold movementAt
        have hh := hb.trans (mul_le_mul_of_nonneg_left (hD t ht htT v hv) hΛ0)
        have hnon : 0 ≤ 60 * K * D * Real.sqrt t := by positivity
        simpa only [id_eq, pow_zero, mul_one, mul_assoc] using hh.trans (le_add_of_nonneg_left hnon)
    | succ k ih =>
        intro t ht htT x v hx hv
        have ht2 : 0 < t/2 := by positivity
        have ht2T : t/2 ≤ T := by linarith
        have hsplit := L.movementAt_split hρ Λ R (K / Real.sqrt (t/2)) (D * (t/2))
          (60 * K * D * Real.sqrt (t/2) + Λ * D * (t/2) * (5/8 : ℝ)^k) t
          hρ0 hρΛ ht (hK (t/2) ht2 ht2T) (hD (t/2) ht2 ht2T)
          (ih (t/2) ht2 ht2T) hx hv
        have hs2 := Real.sq_sqrt ht2.le
        have hst := Real.sq_sqrt ht.le
        have hb : Real.sqrt (t/2) ≤ (3/4) * Real.sqrt t := by
          have hpow : Real.sqrt (t/2) ^ 2 ≤ ((3/4) * Real.sqrt t)^2 := by
            rw [mul_pow, hs2, hst]
            linarith
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hpow
        have hratio : (t/2) / Real.sqrt (t/2) = Real.sqrt (t/2) := by
          rw [div_eq_iff (Real.sqrt_pos.2 ht2).ne']
          nlinarith only [hs2]
        rw [show K / Real.sqrt (t/2) * (D * (t/2)) = K * D * Real.sqrt (t/2) by
          calc
            _ = K * D * ((t/2) / Real.sqrt (t/2)) := by ring
            _ = _ := by rw [hratio]] at hsplit
        rw [pow_succ]
        have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 80 * K * D by positivity)
        nlinarith only [hsplit, hh]
  have hlim : Tendsto (fun k : ℕ ↦ 60 * K * D * Real.sqrt t + Λ * D * t * (5/8 : ℝ)^k)
      atTop (𝓝 (60 * K * D * Real.sqrt t)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (5/8 : ℝ) by norm_num) (by norm_num)).const_mul (Λ * D * t)
        |>.const_add (60 * K * D * Real.sqrt t)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun k ↦ hiter k t ht htT x v hx hv)

omit [SecondCountableTopology H] [MeasurableMul₂ Γ] in
/-- The first moment of the true rotations gives the unweighted displacement
bound used in Lemma 6.1 by the scalar inequality `1 + x ≤ exp x`. -/
theorem displacement_le_of_coordinate_moment {t a : ℝ} (ht : 0 < t) {v : H}
    (hv : ‖v‖ = 1)
    (hm : (∫ g, ⟪L.rotation g v, v⟫ ∂L.law t) = Real.exp (-(a * t))) :
    (∫ g, ‖L.rotation g v - v‖^2 ∂L.law t) ≤ (2 * a) * t := by
  have : IsProbabilityMeasure (L.law t) := L.probability t ht
  have hmeas : Measurable (fun g ↦ ⟪L.rotation g v, v⟫) :=
    (show Continuous (fun w : H ↦ ⟪w, v⟫) from continuous_id.inner continuous_const).measurable.comp
      (L.measurable_rotate v)
  have hi : Integrable (fun g ↦ ⟪L.rotation g v, v⟫) (L.law t) := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    exact Eventually.of_forall fun g ↦ by
      simpa [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, hv] using
        abs_real_inner_le_norm (L.rotation g v) v
  have hI : (∫ g, ‖L.rotation g v - v‖^2 ∂L.law t) =
      ∫ g, (2 : ℝ) - 2 * ⟪L.rotation g v, v⟫ ∂L.law t := by
    apply integral_congr_ae
    filter_upwards [] with g
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, hv]
    ring
  rw [hI, integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul, hm]
  simp only [integral_const, probReal_univ, one_smul]
  linarith only [Real.add_one_le_exp (-(a * t))]

end HalfTimeRotationLaw

end YauGap
