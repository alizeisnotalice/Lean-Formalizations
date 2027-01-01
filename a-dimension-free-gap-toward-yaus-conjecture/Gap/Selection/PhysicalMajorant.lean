module

public import Gap.Selection.SpectralMajorant
public import Gap.Selection.StressGenerator
public import Gap.Selection.SelectionTargets

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace
open scoped BigOperators ContDiff InnerProductSpace

namespace YauGap.Selection

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The actual smooth spectral majorant for the band of radius `3/5`,
using `r = eigenvalue / (3/4)`. -/
def lowBandMajorant (r : ι → ℝ) (u : ι → Amb n → ℝ) (x : Amb n) : ℝ :=
  geometricBandForm r (fun i => u i x) (fun i => u i x)

theorem lowBandMajorant_smooth (r : ι → ℝ) (u : ι → Amb n → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) : ContDiff ℝ ∞ (lowBandMajorant r u) := by
  unfold lowBandMajorant geometricBandForm
  exact ContDiff.sum (fun i _ => ContDiff.sum
    (fun j _ => contDiff_const.mul ((hu i).mul (hu j))))

theorem lowBandMajorant_ge_sq (r : ι → ℝ) (u : ι → Amb n → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) (x : Amb n) :
    (∑ i, u i x)^2 ≤ lowBandMajorant r u x :=
  sq_le_geometricBandForm r (fun i => u i x) hr₀ hr₁

omit [Fintype ι] in
private theorem stress_generator_finset_sum (A : Amb n → End n)
    (s : Finset ι) (f : ι → Amb n → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    Lop A (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, Lop A (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact map_zero (smoothStressGenerator (A := A))
  | @insert i s hi ih =>
      have hsum : ContDiff ℝ ∞ (fun x => ∑ j ∈ s, f j x) :=
        ContDiff.sum (fun j _ => hf j)
      simp only [Finset.sum_insert hi]
      change Lop A (f i + (fun x => ∑ j ∈ s, f j x)) =
        Lop A (f i) + (fun x => ∑ j ∈ s, Lop A (f j) x)
      rw [stress_generator_add (hf i) hsum, ih]

private theorem geometricBandForm_symm (r z w : ι → ℝ) :
    geometricBandForm r z w = geometricBandForm r w z := by
  unfold geometricBandForm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (r j) (r i), mul_comm (z j) (w i)]

/-- The actual pointwise generator majorant in the proof of Lemma 3.3.
The finite geometric representation justifies differentiation without
any dimension-dependent eigenfunction estimates. -/
theorem lowBandMajorant_generator_le {A : Amb n → End n} (r : ι → ℝ) (u : ι → Amb n → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (x : Amb n) (hA : Admissible x (A x))
    (hEig : ∀ i, Lop A (u i) x = (3/4)*r i*u i x) :
    Lop A (lowBandMajorant r u) x ≤ (3/2)*lowBandMajorant r u x := by
  classical
  let z (i : ι) := u i x
  let w (i : ι) := r i * z i
  let k (i j : ι) := (1-r i*r j)⁻¹
  let d (i : ι) := gradient (u i) x
  let B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ := (innerSL ℝ).toLinearMap₁₂.comp (A x).toLinearMap
  have hB (v : Amb n) : 0 ≤ B v v := hA.2.2.1 v
  have hSym (v w : Amb n) : B v w = B w v :=
    (hA.2.1 v w).trans (real_inner_comm _ _)
  have hGrad : 0 ≤ ∑ i, ∑ j, k i j * B (d i) (d j) :=
    geometric_band_bilinear_nonneg B hB hSym r d hr₀ hr₁
  have hScale (i j : ι) : ContDiff ℝ ∞ (fun y => k i j*(u i y*u j y)) :=
    contDiff_const.mul ((hu i).mul (hu j))
  have hSum (i : ι) : ContDiff ℝ ∞ (fun y => ∑ j, k i j*(u i y*u j y)) :=
    ContDiff.sum (fun j _ => hScale i j)
  have hApply : Lop A (lowBandMajorant r u) x =
      ∑ i, ∑ j, k i j * (u i x * Lop A (u j) x + u j x * Lop A (u i) x -
        2*B (d i) (d j)) := by
    change Lop A (fun y => ∑ i, ∑ j, k i j * (u i y*u j y)) x = _
    rw [stress_generator_finset_sum A _ _ hSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [stress_generator_finset_sum A _ _ (hScale i)]
    apply Finset.sum_congr rfl
    intro j _
    change Lop A (k i j • (u i * u j)) x = _
    have hU : ContDiff ℝ ∞ (u i*u j) := (hu i).mul (hu j)
    rw [stress_generator_scale hU, Pi.smul_apply, smul_eq_mul,
      stress_generator_product (hu i) (hu j) x hA]
    rfl
  have hSplit : Lop A (lowBandMajorant r u) x =
      (3/4)*geometricBandForm r z w + (3/4)*geometricBandForm r w z -
        2*(∑ i, ∑ j, k i j * B (d i) (d j)) := by
    rw [hApply]
    calc
      _ = ∑ i, ∑ j, ((3/4)*(k i j*(z i*w j)) + (3/4)*(k i j*(w i*z j)) -
          2*(k i j * B (d i) (d j))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hEig i, hEig j]
        dsimp only [z,w]
        ring
      _ = _ := by simp only [geometricBandForm, k, Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hSplit, ← geometricBandForm_symm r z w]
  have hCross := geometricBandForm_shift_cross_le r z hr₀ hr₁
  change (3/4)*geometricBandForm r z w + (3/4)*geometricBandForm r z w -
    2*(∑ i, ∑ j, k i j * B (d i) (d j)) ≤ (3/2)*geometricBandForm r z z
  change geometricBandForm r z w ≤ geometricBandForm r z z at hCross
  linarith only [hCross, hGrad]

/-- Dimension-free mass bound for the actual majorant of a smooth
intrinsic spectrum in the stated band, once equal eigenvalues are grouped. -/
theorem lowBandMajorant_mass_le {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (hPair : SmoothPair ρ A) (r : ι → ℝ) (u : ι → Amb n → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i ≤ 4/5)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hDistinct : Function.Injective r)
    (hEig : ∀ i x, ‖x‖ = Real.sqrt n → Lop A (u i) x = (3/4)*r i*u i x) :
    (∫ x, lowBandMajorant r u x ∂weighted ρ) ≤
      (25/9) * massSq (weighted ρ) (fun x => ∑ i, u i x) := by
  classical
  let μ := weighted ρ
  let J (i j : ι) := ∫ x, u i x*u j x ∂μ
  let k (i j : ι) := (1-r i*r j)⁻¹
  let hStress := hPair.2.2.1
  have hInt (i j : ι) : Integrable (fun x => u i x*u j x) μ :=
    hStress.integrable ((hu i).continuous.mul (hu j).continuous)
  have hDiag (i : ι) : 0 ≤ J i i := integral_nonneg (fun x => mul_self_nonneg (u i x))
  have hCross (i j : ι) (hne : j ≠ i) : J i j = 0 := by
    have hne' : (3/4 : ℝ)*r i ≠ (3/4)*r j := by
      intro h
      exact hne.symm (hDistinct (by linarith only [h]))
    exact smooth_stress_eigenfunctions_orthogonal hn hPair (hu i) (hu j) hne' (hEig i) (hEig j)
  have hCoeff (i : ι) : k i i ≤ 25/9 := by
    have hSq : r i*r i ≤ (4/5 : ℝ)*(4/5) :=
      mul_le_mul (hr₁ i) (hr₁ i) (hr₀ i) (by norm_num)
    have hPos : 0 < 1-r i*r i := by linarith only [hSq]
    dsimp only [k]
    rw [← one_div]
    apply (div_le_iff₀ hPos).2
    linarith only [hSq]
  have hSum (c : ι → ι → ℝ) :
      (∫ x, ∑ i, ∑ j, c i j * (u i x*u j x) ∂μ) = ∑ i, c i i * J i i := by
    have hc (i j : ι) : Integrable (fun x => c i j * (u i x*u j x)) μ := (hInt i j).const_mul _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hc i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hc i j)]
    simp_rw [integral_const_mul]
    change ∑ j, c i j * J i j = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hCross i j hj, mul_zero])]
    simp
  have hMass : massSq μ (fun x => ∑ i, u i x) = ∑ i, J i i := by
    have h := hSum (fun _ _ => (1 : ℝ))
    simpa only [one_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two, massSq] using h
  calc
    _ = ∑ i, k i i * J i i := hSum k
    _ ≤ ∑ i, (25/9) * J i i :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hCoeff i) (hDiag i))
    _ = _ := by rw [← Finset.mul_sum, hMass]

/-- The positive spectral majorant used at the start of Lemma 3.3.
Arbitrary repeated eigenvalues are grouped before applying orthogonality.
The construction is an actual smooth function on the sphere with uniform
mass and a generator inequality at every sphere point. -/
theorem exists_physical_low_band_majorant (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hPair : SmoothPair ρ A) (z : Amb n → ℝ)
    (hBand : SmoothLowBand A (weighted ρ) z) :
    ∃ w : Amb n → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, 0 ≤ w x) ∧
      (∀ᵐ x ∂weighted ρ, (z x)^2 ≤ w x) ∧
      (∫ x, w x ∂weighted ρ) ≤ (25/9)*massSq (weighted ρ) z ∧
      ∀ x, ‖x‖ = Real.sqrt n → Lop A w x ≤ (3/2)*w x := by
  classical
  obtain ⟨_, d, u, eigenvalue, hEig, hz⟩ := hBand
  let levels : Finset ℝ := Finset.univ.image eigenvalue
  let r (i : levels) : ℝ := (4/3)*i.val
  let v (i : levels) (x : Amb n) : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j => eigenvalue j = i.val), u j x
  have hInj : Function.Injective r := by
    intro i j h
    apply Subtype.ext
    dsimp [r] at h
    linarith only [h]
  have hBounds (i : levels) : 0 ≤ r i ∧ r i ≤ 4/5 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    have h₀ := (hEig j).1
    have h₁ := (hEig j).2.1
    dsimp [r]
    rw [← hj]
    constructor <;> linarith only [h₀, h₁]
  have hv (i : levels) : ContDiff ℝ ∞ (v i) :=
    ContDiff.sum (fun j _ => (hEig j).2.2.1)
  have hvEig (i : levels) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      Lop A (v i) x = (3/4)*r i*v i x := by
    dsimp only [v]
    rw [stress_generator_finset_sum A _ _ (fun j => (hEig j).2.2.1), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(hEig j).2.2.2 x hx, (Finset.mem_filter.mp hj).2]
    dsimp [r]
    ring
  have hvz (x : Amb n) : (∑ i, v i x) = ∑ j, u j x := by
    let fiber (l : ℝ) := ∑ j ∈ Finset.univ.filter (fun j => eigenvalue j = l), u j x
    change (∑ i ∈ levels.attach, fiber (i : ℝ)) = _
    rw [Finset.sum_attach]
    exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem eigenvalue hj) (fun j => u j x)
  let w := lowBandMajorant r v
  have hr₁ (i : levels) : r i < 1 := (hBounds i).2.trans_lt (by norm_num)
  refine ⟨w, lowBandMajorant_smooth r v hv, ?_, ?_, ?_, ?_⟩
  · intro x
    exact geometricBandForm_nonneg _ _ (fun i => (hBounds i).1) hr₁
  · filter_upwards [hz] with x hx
    rw [hx, ← hvz]
    exact lowBandMajorant_ge_sq _ _ (fun i => (hBounds i).1) hr₁ x
  · have hMass : massSq (weighted ρ) (fun x => ∑ i, v i x) = massSq (weighted ρ) z := by
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      rw [hvz, hx]
    rw [← hMass]
    exact lowBandMajorant_mass_le hn hPair r v (fun i => (hBounds i).1)
      (fun i => (hBounds i).2) hv hInj hvEig
  · intro x hx
    exact lowBandMajorant_generator_le r v (fun i => (hBounds i).1) hr₁ hv x
      (hPair.2.2.2 x hx).2.1 (fun i => hvEig i x hx)

end YauGap.Selection
