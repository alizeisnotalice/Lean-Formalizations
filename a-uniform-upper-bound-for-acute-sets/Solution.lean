module

public import Mathlib
public import AcuteSets.PaperMain
public import Solution.Hausdorff

@[expose] public section

namespace PalomarQ20

open MeasureTheory
open scoped Classical RealInnerProductSpace ENNReal

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

def Acute (S : Set (Vec d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → 0 < ⟪x - y, z - y⟫

noncomputable def acuteMaximum (d : ℕ) : ℕ∞ :=
  ⨆ S : Set (Vec d), ⨆ (_ : Acute S), S.encard

/- The first change of coordinates. M represents the original inner product. -/
noncomputable def hull (S : Finset (Vec d)) : Set (Vec d) :=
  convexHull ℝ (S : Set (Vec d))

noncomputable def halfDifference (S : Finset (Vec d)) : Set (Vec d) :=
  {z | ∃ x ∈ hull S, ∃ y ∈ hull S, z = (1 / 2 : ℝ) • (x - y)}

def Normalized (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) : Prop :=
  2 ≤ d ∧ 2 ≤ S.card ∧ (interior (hull S)).Nonempty ∧
  (∀ x y, ⟪x, M y⟫ = ⟪M x, y⟫) ∧ (∀ x, x ≠ 0 → 0 < ⟪x, M x⟫) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → 0 < ⟪x - y, M (z - y)⟫) ∧
  (∀ a : Vec d, (∫ u in halfDifference S, ⟪a, u⟫ ^ 2) =
    volume.real (halfDifference S) * ‖a‖ ^ 2)

noncomputable def mass (S : Finset (Vec d)) : ℝ := (S.card : ℝ) / 2 ^ d

noncomputable def spread (f : ℝ) : ℝ :=
  max (f - 1 / 2) (max (6 * f / 5 - 611 / 1000) (7 * f / 5 - 373 / 500))

abbrev Edges (d : ℕ) := Finset (Vec d × Vec d)

def Matching (S : Finset (Vec d)) (A : Edges d) : Prop :=
  (∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) ∧
  (∀ e ∈ A, ∀ g ∈ A, e ≠ g → e.1 ≠ g.1 ∧ e.1 ≠ g.2 ∧ e.2 ≠ g.1 ∧ e.2 ≠ g.2)

noncomputable def endpointMass (A : Edges d) : ℝ := 2 * (A.card : ℝ) / 2 ^ d

noncomputable def secondSpread (f : ℝ) : ℝ :=
  4 * ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..f, (Real.log (1 - u)) ^ 2) - f

noncomputable def projectedVariance (S : Finset (Vec d)) (e : Vec d) : ℝ :=
  let m := (∑ p ∈ S, ⟪e, p⟫) / (S.card : ℝ)
  (∑ p ∈ S, (⟪e, p⟫ - m) ^ 2) / (S.card : ℝ)

noncomputable def beta (f : ℝ) : ℝ :=
  let z := spread f ^ 2 / (6 * (1 + f + 1 / 2000) ^ 2)
  let v := max (secondSpread f) 0 / (2403 / 100)
  max (2 * z / (4 + z)) (v / 2 + 3 * v ^ 2 / 8)

/- The second change of coordinates and surface area in Euclidean units. -/
noncomputable def area (C : Set (Vec d)) : Measure (Vec d) :=
  (volume (Metric.ball (0 : Vec (d - 1)) 1) / (2 : ℝ≥0∞) ^ (d - 1)) •
    (μH[(d : ℝ) - 1] : Measure (Vec d)).restrict (frontier C)

def Packing (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d)) : Prop :=
  Normalized S M ∧ (∃ r : ℝ, 0 < r ∧ T = r • M) ∧
    C = T '' halfDifference S ∧ area C Set.univ = volume C

noncomputable def mu (C : Set (Vec d)) : Measure (Vec d) :=
  (volume C)⁻¹ • (volume : Measure (Vec d))

noncomputable def surfaceLaw (C : Set (Vec d)) : Measure (Vec d) :=
  (volume C)⁻¹ • area C

noncomputable def supportValue (C : Set (Vec d)) (w : Vec d) : ℝ :=
  sSup ((fun y => ⟪w, y⟫) '' C)

noncomputable def arrows (S : Finset (Vec d)) (T : Vec d →ₗ[ℝ] Vec d)
    (C : Set (Vec d)) (x : Vec d) : Edges d :=
  (S.product S).filter (fun e => x - T (e.2 - e.1) ∈ interior C)

noncomputable def tangentRadius (C : Set (Vec d)) (y : Vec d) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ n : Vec d, ‖n‖ = 1 ∧ (∀ z ∈ C, ⟪n, z - y⟫ ≤ 0) ∧
    Metric.closedBall (y - r • n) r ⊆ C}

noncomputable def radiusTail (C : Set (Vec d)) (v : ℝ) : ℝ≥0∞ :=
  surfaceLaw C {y | v ≤ tangentRadius C y}

noncomputable def rayMeasure : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))

noncomputable def hit (C : Set (Vec d)) (t : ℝ) (x : Vec d) : ℝ :=
  (ProbabilityTheory.stdGaussian (Vec d)).real {g | x + t • g ∈ C}

noncomputable def heat (C : Set (Vec d)) (t : ℝ) : ℝ :=
  ∫ x in Cᶜ, hit C t x ∂(mu C)

noncomputable def weightedHeat (S : Finset (Vec d)) (T : Vec d →ₗ[ℝ] Vec d)
    (C : Set (Vec d)) (t : ℝ) : ℝ :=
  ∫ x in Cᶜ, endpointMass (arrows S T C x) * hit C t x ∂(mu C)

noncomputable def gaussianTail (z : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici z)

noncomputable def outerGain (C : Set (Vec d)) (t h b : ℝ) : ℝ :=
  ∫ y, (∫ η in (0 : ℝ)..(b * tangentRadius C y), gaussianTail ((h + η) / t)) ∂(surfaceLaw C)

noncomputable def innerGain (C : Set (Vec d)) (t h b : ℝ) : ℝ :=
  ∫ y, (∫ η in (0 : ℝ)..(min h (b * max (tangentRadius C y - h) 0)),
    gaussianTail ((h - η) / t)) ∂(surfaceLaw C)

noncomputable def densityError (t h : ℝ) : ℝ :=
  ∫ s in Set.Ioi h, gaussianTail (s / t) * (Real.exp s - 1 + s)


open AcuteSets hiding hull endpointMass supportValue arrows tangentRadius
open scoped Matrix MatrixOrder Pointwise

/-- Use an integer upper bound common to the whole family before taking the supremum. -/
theorem theorem_1_1 (d : ℕ) (hd : 2 ≤ d) :
    2000 * acuteMaximum d < 1999 * (2 : ℕ∞) ^ d := by
  let k : ℕ := (1999 * 2 ^ d - 1) / 2000
  have hpos : 0 < 1999 * (2 : ℕ) ^ d := by positivity
  have hk : 2000 * k < 1999 * (2 : ℕ) ^ d := by unfold k; omega
  have hmax : acuteMaximum d ≤ (k : ℕ∞) := by
    unfold acuteMaximum
    refine iSup_le fun S => iSup_le fun h => ?_
    obtain ⟨hfin, hlt⟩ := acute_set_finite_and_strict d hd S h
    have hc : 2000 * (S.ncard : ℝ) < 1999 * (2 : ℝ) ^ d := by linarith
    have hn : 2000 * S.ncard < 1999 * (2 : ℕ) ^ d := by exact_mod_cast hc
    have hnk : S.ncard ≤ k := by unfold k; omega
    exact Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨hfin, hnk⟩
  exact lt_of_le_of_lt (mul_le_mul_right hmax 2000) (by exact_mod_cast hk)

namespace Transport

/-- Realize the given positive definite metric in Euclidean coordinates. -/
theorem factor (M : Vec d →ₗ[ℝ] Vec d)
    (hs : ∀ x y, ⟪x, M y⟫ = ⟪M x, y⟫)
    (hp : ∀ x, x ≠ 0 → 0 < ⟪x, M x⟫) :
    ∃ F : Vec d ≃L[ℝ] Vec d, ∀ x y, ⟪F x, F y⟫ = ⟪x, M y⟫ := by
  let e (i : Fin d) : Vec d := (coord d).symm (Pi.single i 1)
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j => ⟪e i, M (e j)⟫
  have hexp (x : Vec d) : ∑ i, (coord d x i) • e i = x := by
    apply (coord d).injective
    rw [map_sum]
    funext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hpair (x y : Vec d) : star (coord d x) ⬝ᵥ (A *ᵥ coord d y) = ⟪x, M y⟫ := by
    conv_rhs =>
      rw [← hexp x, ← hexp y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
      Finset.mul_sum, A]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hA : A.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · apply Matrix.IsHermitian.ext
      intro i j
      simp only [A, star_trivial]
      rw [hs (e j) (e i), real_inner_comm]
    · intro a ha
      let x := (coord d).symm a
      have hx : x ≠ 0 := fun he => ha (by
        rw [← (coord d).apply_symm_apply a]
        change coord d x = 0
        rw [he, map_zero])
      have h := hp x hx
      rw [← hpair] at h
      simpa only [x, ContinuousLinearEquiv.apply_symm_apply] using h
  have hfac' : ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B ∧ A = Bᴴ * B :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hA.isStrictlyPositive
  obtain ⟨B, hB, hfac⟩ := hfac'
  have hi : Function.Injective B.mulVecLin := Matrix.mulVec_injective_of_isUnit hB
  let F₀ := (LinearEquiv.ofBijective B.mulVecLin
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  let F := ((coord d).trans F₀).trans (coord d).symm
  have hF (x : Vec d) : coord d (F x) = B *ᵥ coord d x :=
    (coord d).apply_symm_apply _
  refine ⟨F, fun x y => ?_⟩
  rw [← hpair, hfac, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star, ← hF, ← hF]
  simp only [dotProduct, Pi.star_apply, star_trivial, PiLp.inner_apply,
    RCLike.inner_apply, RCLike.conj_to_real]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

abbrev EquivE (d : ℕ) := Vec d ≃L[ℝ] Vec d

noncomputable def pts (F : EquivE d) (S : Finset (Vec d)) :=
  S.map ⟨F, F.injective⟩

theorem mem_pts (F : EquivE d) (S : Finset (Vec d)) (x : Vec d) :
    F x ∈ pts F S ↔ x ∈ S := by
  simp [pts, F.injective.eq_iff]

theorem coe_pts (F : EquivE d) (S : Finset (Vec d)) :
    (pts F S : Set (Vec d)) = F '' (S : Set (Vec d)) := by
  ext x
  simp [pts]

theorem subset_pts (F : EquivE d) {H S : Finset (Vec d)} (h : H ⊆ S) :
    pts F H ⊆ pts F S := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
  exact (mem_pts F S z).mpr (h hz)

theorem hull_pts (F : EquivE d) (S : Finset (Vec d)) :
    AcuteSets.hull (pts F S) = F '' hull S := by
  unfold AcuteSets.hull hull
  rw [coe_pts]
  exact (LinearMap.image_convexHull F.toLinearMap _).symm

theorem difference_pts (F : EquivE d) (S : Finset (Vec d)) :
    differenceBody (pts F S) = F '' halfDifference S := by
  rw [differenceBody, hull_pts]
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(1/2:ℝ) • (x-y), ⟨x, hx, y, hy, rfl⟩, by rw [map_smul, map_sub]⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    rw [map_smul, map_sub]
    exact ⟨F x - F y, ⟨F x, Set.mem_image_of_mem F hx, F y, Set.mem_image_of_mem F hy, rfl⟩, rfl⟩

theorem coordinates {S : Finset (Vec d)} {M : Vec d →ₗ[ℝ] Vec d} (h : Normalized S M) :
    ∃ F : EquivE d, (∀ x y, ⟪F x, F y⟫ = ⟪x, M y⟫) ∧
      IsAcute (pts F S : Set (Vec d)) ∧ (interior (AcuteSets.hull (pts F S))).Nonempty ∧
      ∀ a, directionalMoment (F.symm '' differenceBody (pts F S)) a = ‖a‖ ^ 2 := by
  obtain ⟨_, _, hfull, hs, hp, ha, hcov⟩ := h
  obtain ⟨F, hF⟩ := factor M hs hp
  have hfull' : (interior (AcuteSets.hull (pts F S))).Nonempty := by
    rw [hull_pts]
    change (interior (F.toHomeomorph '' hull S)).Nonempty
    rw [← F.toHomeomorph.image_interior]
    exact hfull.image _
  refine ⟨F, hF, ?_, hfull', ?_⟩
  · rw [coe_pts]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hxz hyz
    rw [← map_sub, ← map_sub, hF]
    exact ha x hx y hy z hz (fun h => hxy (congrArg F h))
      (fun h => hxz (congrArg F h)) (fun h => hyz (congrArg F h))
  · intro a
    have he : F.symm '' differenceBody (pts F S) = halfDifference S := by
      rw [difference_pts, ← Set.image_comp]
      simp [Function.comp_def]
    have hpos : 0 < volume.real (F.symm '' differenceBody (pts F S)) := by
      rw [measureReal_def, Measure.addHaar_image_continuousLinearEquiv volume F.symm,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
      exact mul_pos (abs_pos.mpr (LinearEquiv.isUnit_det' F.symm.toLinearEquiv).ne_zero)
        (D_positive_of_hull_interior hfull')
    rw [he] at hpos
    rw [he, directionalMoment, hcov, inv_mul_cancel_left₀ hpos.ne']

theorem scale (x : ℝ) (d : ℕ) : (1/2:ℝ) ^ d * x = x / 2 ^ d := by
  rw [div_pow, one_pow]
  ring

theorem sum_pts (F : EquivE d) (H : Finset (Vec d)) (g : Vec d → ℝ) :
    (∑ p ∈ pts F H, g (F.symm p)) = ∑ p ∈ H, g p := by
  simp [pts, Finset.sum_map]

theorem mass_pts (F : EquivE d) (S : Finset (Vec d)) :
    (1/2:ℝ) ^ d * (pts F S).card = mass S := by
  rw [scale]
  simp [pts, mass]

theorem spread_eq (f : ℝ) : AcuteSets.L1 f = spread f := by
  simp only [AcuteSets.L1, spread, max_assoc]

theorem secondSpread_eq (f : ℝ) (hf : 0 ≤ f) : AcuteSets.L2 f = secondSpread f := by
  unfold AcuteSets.L2 laplaceQuantileSq secondSpread
  rw [integral_div, intervalIntegral.integral_of_le hf, integral_Ioc_eq_integral_Ioo]
  ring

end Transport
open Transport

namespace Transport

noncomputable def edge (F : EquivE d) : Vec d × Vec d ↪ Vec d × Vec d where
  toFun e := (F e.1, F e.2)
  inj' := by
    intro e g h
    exact Prod.ext (F.injective (congrArg Prod.fst h)) (F.injective (congrArg Prod.snd h))

theorem edge_mass (F : EquivE d) (A : Edges d) :
    (1/2:ℝ) ^ d * (2 * ((A.map (edge F)).card : ℝ)) = endpointMass A := by
  simp [endpointMass, div_eq_mul_inv]
  ring

theorem directed {k : ℕ} {S : Finset (Vec (k+1))} {A : Edges (k+1)} (F : EquivE (k+1)) :
    Matching S A ↔ IsDirectedMatching (pts F S) (A.map (edge F)) := by
  constructor
  · intro h
    constructor
    · intro e he
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨h₁, h₂, h₃⟩ := h.1 g hg
      exact ⟨(mem_pts F S _).mpr h₁, (mem_pts F S _).mpr h₂, fun heq => h₃ (F.injective heq)⟩
    · intro e he g hg hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hg
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2 p hp q hq (fun h => hne (congrArg (edge F) h))
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      change z ∈ ({F p.1, F p.2} : Finset _) at hz
      change z ∈ ({F q.1, F q.2} : Finset _) at hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with heq | heq
      · exact h₁ (F.injective heq)
      · exact h₂ (F.injective heq)
      · exact h₃ (F.injective heq)
      · exact h₄ (F.injective heq)
  · intro h
    have hm (e) (he : e ∈ A) : edge F e ∈ A.map (edge F) :=
      Finset.mem_map.mpr ⟨e, he, rfl⟩
    constructor
    · intro e he
      obtain ⟨h₁, h₂, h₃⟩ := h.1 _ (hm e he)
      exact ⟨(mem_pts F S _).mp h₁, (mem_pts F S _).mp h₂, fun heq => h₃ (congrArg F heq)⟩
    · intro e he g hg hne
      have hd : Disjoint ({F e.1, F e.2} : Finset _) ({F g.1, F g.2} : Finset _) :=
        h.2 (hm e he) (hm g hg) (fun heq => hne ((edge F).injective heq))
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
      · exact Finset.disjoint_left.mp hd (show F e.1 ∈ ({F e.1, F e.2} : Finset _) by simp) (by simp [heq])
      · exact Finset.disjoint_left.mp hd (show F e.1 ∈ ({F e.1, F e.2} : Finset _) by simp) (by simp [heq])
      · exact Finset.disjoint_left.mp hd (show F e.2 ∈ ({F e.1, F e.2} : Finset _) by simp) (by simp [heq])
      · exact Finset.disjoint_left.mp hd (show F e.2 ∈ ({F e.1, F e.2} : Finset _) by simp) (by simp [heq])

end Transport

theorem lemma_2_1 (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) (hS : Normalized S M)
    (H : Finset (Vec d)) (hH : H ⊆ S) (a : Vec d) (ha : ‖a‖ = 1) (c : ℝ) :
    Real.sqrt 2 * (∑ p ∈ H, |⟪a, p⟫ - c|) / 2 ^ d ≥ spread (mass H) := by
  have hd := hS.1
  cases d with
  | zero => omega
  | succ k =>
    obtain ⟨F, _, hac, hfull, hcov⟩ := coordinates hS
    have h := first_moment_spread F.symm hac hfull hcov (pts F H) (subset_pts F hH) ha c
    dsimp only at h
    rw [mass_pts, max_assoc, mul_assoc, scale] at h
    rw [mul_div_assoc]
    simpa [spread, pts, Finset.sum_map] using h

theorem lemma_2_2 (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) (hS : Normalized S M)
    (A : Edges d) (hA : Matching S A) (n : Vec d) (hn : ‖n‖ = 1) :
    (∑ e ∈ A, ⟪n, e.2 - e.1⟫) / 2 ^ d ≤
      (2 - mass S + endpointMass A) * Real.sqrt 3 / 2 := by
  have hd := hS.1
  cases d with
  | zero => omega
  | succ k =>
    obtain ⟨F, _, hac, hfull, hcov⟩ := coordinates hS
    have h := projected_length F.symm hac hfull hcov _ ((directed F).mp hA) hn
    dsimp only at h
    rw [mass_pts, edge_mass, scale] at h
    simpa [edge, Finset.sum_map] using h

theorem lemma_2_3 (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) (hS : Normalized S M)
    (H : Finset (Vec d)) (hH : H ⊆ S) (e : Vec d) (he : ‖e‖ = 1) (c : ℝ) :
    (∑ p ∈ H, (⟪e, p⟫ - c) ^ 2) / 2 ^ d ≥ secondSpread (mass H) ∧
    mass S * projectedVariance S e ≤ 4 / mass S - mass S := by
  have hd := hS.1
  cases d with
  | zero => omega
  | succ k =>
    obtain ⟨F, _, hac, hfull, hcov⟩ := coordinates hS
    constructor
    · have h := subset_second_spread F.symm hac hfull hcov (pts F H) (subset_pts F hH) he c
      rw [mass_pts, Transport.secondSpread_eq _ (by unfold mass; positivity), scale] at h
      simpa [pts, Finset.sum_map] using h
    · have h := vertex_variance_upper F.symm hac hfull hcov he
      dsimp only at h
      rw [mass_pts] at h
      simpa [projectedVariance, vertexVariance, vertexMean, pts, Finset.sum_map] using h

theorem proposition_3_1 (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) (hS : Normalized S M)
    (A : Edges d) (hA : Matching S A) (n : Vec d) (hn : ‖n‖ = 1)
    (θ : ℝ) (ht : θ < Real.pi / 2)
    (hang : ∀ e ∈ A, InnerProductGeometry.angle (e.2 - e.1) n ≤ θ)
    (hf : 1 / 2 < endpointMass A) :
    spread (endpointMass A) ≤ Real.sqrt 6 * (2 - mass S + endpointMass A) * Real.tan θ ∧
    (θ ≤ Real.pi / 4 →
      secondSpread (endpointMass A) ≤ 8 * (4 / mass S - mass S) * Real.sin θ ^ 2) := by
  have hd := hS.1
  cases d with
  | zero => omega
  | succ k =>
    obtain ⟨F, _, hac, hfull, hcov⟩ := coordinates hS
    have hang' : ∀ e ∈ A.map (edge F), InnerProductGeometry.angle n (edgeVec F.symm e) ≤ θ := by
      intro e he
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp he
      rw [InnerProductGeometry.angle_comm]
      simpa [edgeVec, edge] using hang g hg
    have h := matching_cone_literal F.symm (by omega) hac hfull hcov ((directed F).mp hA)
      (by rw [edge_mass]; exact hf) hn ht hang'
    dsimp only at h
    rw [mass_pts, edge_mass, Transport.spread_eq, Transport.secondSpread_eq _ (by linarith)] at h
    exact h

namespace Transport

variable {S : Finset (Vec d)} {M T : Vec d →ₗ[ℝ] Vec d} {C : Set (Vec d)}

theorem packing_coordinates (hp : Packing S M T C) :
    ∃ (F : EquivE d) (r : ℝ), 0 < r ∧ IsAcute (pts F S : Set (Vec d)) ∧
      (interior (AcuteSets.hull (pts F S))).Nonempty ∧
      (∀ a, directionalMoment (F.symm '' differenceBody (pts F S)) a = ‖a‖ ^ 2) ∧
      (∀ x, secondMap F.symm r (F x) = T x) ∧ secondBody F.symm r (pts F S) = C := by
  obtain ⟨F, hF, hac, hfull, hcov⟩ := coordinates hp.1
  obtain ⟨r, hr, hT⟩ := hp.2.1
  have hm (x : Vec d) : secondMap F.symm r (F x) = T x := by
    apply ext_inner_left ℝ
    intro y
    rw [← F.symm_apply_apply y, secondMap_pair, hF, hT, LinearMap.smul_apply,
      real_inner_smul_right, F.symm_apply_apply]
  refine ⟨F, r, hr, hac, hfull, hcov, hm, ?_⟩
  rw [secondBody, difference_pts, ← Set.image_comp, hp.2.2.1]
  exact congrArg (fun f : Vec d → Vec d => f '' halfDifference S) (funext hm)

theorem arrow_iff (F : EquivE d) (r : ℝ) (hm : ∀ x, secondMap F.symm r (F x) = T x)
    (hc : secondBody F.symm r (pts F S) = C) (x : Vec d) (e : Vec d × Vec d) :
    e ∈ arrows S T C x ↔ HasArrow F.symm r (pts F S) x (F e.1) (F e.2) := by
  have hprod : e ∈ S.product S ↔ e.1 ∈ S ∧ e.2 ∈ S := Finset.mem_product
  rw [arrows, Finset.mem_filter, hprod, HasArrow, mem_pts, mem_pts,
    ← map_sub F, hm, hc, and_assoc]

theorem arrow_map (F : EquivE d) (r : ℝ) (hm : ∀ x, secondMap F.symm r (F x) = T x)
    (hc : secondBody F.symm r (pts F S) = C) (x : Vec d) :
    (arrows S T C x).map (edge F) = AcuteSets.arrows F.symm r (pts F S) x := by
  ext e
  rw [Finset.mem_map, mem_arrows_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (arrow_iff F r hm hc x g).mp hg
  · rintro h
    let g := (F.symm e.1, F.symm e.2)
    have he : edge F g = e := by simp [edge, g]
    refine ⟨g, (arrow_iff F r hm hc x g).mpr ?_, he⟩
    simpa [g] using h

end Transport

theorem lemma_4_1 (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d))
    (hp : Packing S M T C) (x : Vec d) (hx : x ∉ C) :
    Matching S (arrows S T C x) ∧
    ∀ e ∈ arrows S T C x,
      let w := e.2 - e.1
      let ω := ‖w‖⁻¹ • w
      let y := x - T w
      let l := ⟪ω, x⟫ - supportValue C ω
      l = supportValue C (-ω) + ⟪ω, y⟫ ∧
      Metric.infDist y (frontier C) ≤ l ∧ l ≤ Metric.infDist x C := by
  have hd := hp.1.1
  cases d with
  | zero => omega
  | succ k =>
    obtain ⟨F, r, hr, hac, _, _, hm, hc⟩ := packing_coordinates hp
    have hx' : x ∉ secondBody F.symm r (pts F S) := by rwa [hc]
    constructor
    · rw [directed F, arrow_map F r hm hc]
      exact arrows_matching_isDirected F.symm hr hac hx'
    · intro e he
      have h := arrow_height_literal F.symm hr hac hx' ((arrow_iff F r hm hc x e).mp he)
      dsimp only at h ⊢
      rw [← map_sub F, F.symm_apply_apply, hm, hc] at h
      exact h.2

namespace Surface

open Set Metric
variable {n m : ℕ}

abbrev Frame (n : ℕ) := OrthonormalBasis (Fin (n+1)) ℝ (Vec (n+1))

theorem isometry_plane (B : Frame n) (a : ℝ) :
    Isometry (fun u : Vec n => facetPoint B a (coord n u)) := by
  apply isometry_iff_dist_eq.mpr
  intro u v
  rw [← B.repr.isometry.dist_eq, dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h (x : Vec n) (i : Fin (n+1)) :
      B.repr (facetPoint B a (coord n x)) i = realCons a (coord n x) i :=
    congrFun ((basisCoords B).apply_symm_apply (realCons a (coord n x))) i
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, h, realCons, Fin.cons_zero, Fin.cons_succ, sub_self, zero_pow
    (by decide : (2 : ℕ) ≠ 0), zero_add]
  rfl

noncomputable def sigma (n : ℕ) : Measure (Vec (n+1)) :=
  (volume (ball (0 : Vec n) 1) / (2 : ℝ≥0∞)^n) •
    (μH[(n : ℝ)] : Measure (Vec (n+1)))

theorem area_apply (U C : Set (Vec (n+1))) :
    area C U = sigma n (U ∩ frontier C) := by
  simp only [area, sigma, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right, Measure.smul_apply, Measure.restrict_apply' isClosed_frontier.measurableSet]

theorem plane_area (hn : 1 ≤ n) (B : Frame n) (a : ℝ) (U : Set (Vec (n+1)))
    (hU : MeasurableSet U) (hp : ∀ x ∈ U, ⟪B 0, x⟫ = a) :
    sigma n U = volume (facetPoint B a ⁻¹' U) := by
  let V := facetPoint B a ⁻¹' U
  let W := coord n ⁻¹' V
  let f := fun u : Vec n => facetPoint B a (coord n u)
  have he : U = f '' W := by
    ext x
    constructor
    · intro hx
      let z := Fin.tail (basisCoords B x)
      have hz : facetPoint B a z = x := by
        rw [facetPoint, ← hp x hx, ← basisCoords_first]
        change (basisCoords B).symm (Fin.cons (basisCoords B x 0) (Fin.tail (basisCoords B x))) = x
        rw [Fin.cons_self_tail, (basisCoords B).symm_apply_apply]
      have hfx : f ((coord n).symm z) = x := by
        unfold f
        rw [(coord n).apply_symm_apply, hz]
      exact ⟨_, show f ((coord n).symm z) ∈ U by rwa [hfx], hfx⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hV : MeasurableSet V := hU.preimage (facetPoint_continuous B a).measurable
  calc
    sigma n U = sigma n (f '' W) := congrArg (sigma n) he
    _ = volume W := by
      rw [sigma, Measure.smul_apply, smul_eq_mul,
        (isometry_plane B a).hausdorffMeasure_image (Or.inl (by positivity : 0 ≤ (n:ℝ))) W]
      exact euclidean_area n hn W
    _ = volume V := (coord_preserving n).measure_preimage hV.nullMeasurableSet

variable (N : Fin (m+1) → Vec (n+1)) (b : Fin (m+1) → ℝ)

theorem on_boundary (hN : ∀ i, ‖N i‖ = 1) {x : Vec (n+1)} (hx : x ∈ halfspaceBody N b)
    (i : Fin (m+1)) (hi : ⟪N i, x⟫ = b i) : x ∈ frontier (halfspaceBody N b) := by
  refine ⟨subset_closure hx, ?_⟩
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hy : x + (r/2) • N i ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      hN i, mul_one]
    linarith
  have hh : ⟪N i, x + (r/2) • N i⟫ ≤ b i := hball hy i
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN i, hi] at hh
  linarith

theorem facet_disjoint : Pairwise (fun i j => Disjoint (openFacet N b i) (openFacet N b j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hx hy => (hx.2 j hij.symm).ne hy.1

theorem boundary_area (hn : 1 ≤ n) (hN : ∀ i, ‖N i‖ = 1)
    (hb : ∀ i, 0 < b i) (hp : Function.Injective (fun i => (N i, b i)))
    (hc : IsCompact (halfspaceBody N b)) (B : Fin (m+1) → Frame n) (hB : ∀ i, B i 0 = N i)
    (U : Set (Vec (n+1))) (hU : MeasurableSet U) :
    area (halfspaceBody N b) U =
      ∑ i, volume (facetPoint (B i) (b i) ⁻¹' U ∩ facetBase N b i (B i)) := by
  let P := fun i => U ∩ openFacet N b i
  let Q := fun i => U ∩ (halfspaceBody N b ∩ {x | ⟪N i, x⟫ = b i})
  have hP (i) : MeasurableSet (P i) := hU.inter (openFacet_measurable N b i)
  have hQ (i) : MeasurableSet (Q i) := hU.inter (hc.measurableSet.inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet)
  have hlo : (⋃ i, P i) ⊆ U ∩ frontier (halfspaceBody N b) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨hi.1, on_boundary N b hN (openFacet_subset_body N b i hi.2) i hi.2.1⟩
  have hhi : U ∩ frontier (halfspaceBody N b) ⊆ ⋃ i, Q i := by
    rintro x ⟨hx, hf⟩
    have hx' : x ∈ halfspaceBody N b := by
      have hm : x ∈ closure (halfspaceBody N b) := hf.1
      rwa [hc.isClosed.closure_eq] at hm
    obtain ⟨i, hi⟩ := minSlack_attained N b x
    have hd := Metric.infDist_zero_of_mem hf
    rw [minSlack_eq_boundaryDist N b hN hc hx', hi, slack] at hd
    exact mem_iUnion.mpr ⟨i, hx, hx', (sub_eq_zero.mp hd).symm⟩
  have hdis : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    exact Disjoint.mono inter_subset_right inter_subset_right (facet_disjoint N b hij)
  rw [area_apply]
  apply le_antisymm
  · refine (measure_mono hhi).trans ((measure_iUnion_fintype_le (sigma n) Q).trans ?_)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [plane_area hn (B i) (b i) (Q i) (hQ i) (fun x hx => by rw [hB i]; exact hx.2.2)]
    have he : facetPoint (B i) (b i) ⁻¹' Q i =
        facetPoint (B i) (b i) ⁻¹' U ∩ closedFacetBase N b i (B i) := by
      ext z
      simp [Q, closedFacetBase, ← hB i, facetPoint_plane]
    rw [he]
    have hsame : facetPoint (B i) (b i) ⁻¹' U =ᵐ[volume] facetPoint (B i) (b i) ⁻¹' U :=
      ae_eq_set.mpr ⟨by simp,by simp⟩
    exact measure_congr (ae_eq_set_inter hsame
      (closedFacetBase_ae_eq N b hN hb hp i (B i) (hB i)))
  · refine le_trans ?_ (measure_mono hlo)
    rw [measure_iUnion hdis hP, tsum_fintype]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    exact (plane_area hn (B i) (b i) (P i) (hP i)
      (fun x hx => by rw [hB i]; exact hx.2.1)).symm

theorem radius_on_facet (hN : ∀ i, ‖N i‖ = 1) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) {y : Vec (n+1)} (hy : y ∈ openFacet N b i) :
    tangentRadius (halfspaceBody N b) y = AcuteSets.tangentRadius N b i hne y := by
  have hy' := openFacet_subset_body N b i hy
  have hpos := tangentRadius_pos N b hN i hne hy
  unfold tangentRadius
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨hpos.le, N i, hN i, ?_, (tangentRadius_ball_iff N b hN i hne hy' hpos.le).mpr le_rfl⟩
    intro z hz
    rw [inner_sub_right, hy.1]
    exact sub_nonpos.mpr (hz i)
  · rintro r ⟨hr, v, hv, _, hball⟩
    rcases hr.eq_or_lt with hzero | hr'
    · exact hzero ▸ hpos.le
    have hb := tangent_support_lower hr (hN i) hball
      (show ∀ z ∈ halfspaceBody N b, ⟪N i,z⟫ ≤ b i from fun _ hz => hz i)
    rw [inner_sub_right, real_inner_smul_right, hy.1] at hb
    have hdot : 1 ≤ ⟪N i,v⟫ := by
      apply (mul_le_mul_iff_right₀ hr').mp
      linarith
    have he : N i = v := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      refine le_antisymm ?_ (sq_nonneg _)
      rw [norm_sub_sq_real, hN i, hv]
      linarith
    rw [← he] at hball
    exact (tangentRadius_ball_iff N b hN i hne hy' hr).mp hball

/-- Use a measurable representative only on the union of the open facets. -/
theorem radius_push (hn : 1 ≤ n) (hN : ∀ i, ‖N i‖ = 1)
    (hb : ∀ i, 0 < b i) (hp : Function.Injective (fun i => (N i, b i)))
    (hc : IsCompact (halfspaceBody N b)) (B : Fin (m+1) → Frame n) (hB : ∀ i, B i 0 = N i)
    (hne : ∀ i, (positiveCoeffs N i).Nonempty) :
    AEMeasurable (tangentRadius (halfspaceBody N b)) (surfaceLaw (halfspaceBody N b)) ∧
    (surfaceLaw (halfspaceBody N b)).map (tangentRadius (halfspaceBody N b)) =
      radiusLaw N b hne B := by
  let f : Vec (n+1) → ℝ := fun x =>
    ∑ i, (openFacet N b i).indicator (AcuteSets.tangentRadius N b i (hne i)) x
  have hf : Measurable f := by
    apply Finset.measurable_fun_sum
    exact fun i _ => (tangentRadius_continuous N b i (hne i)).measurable.indicator
      (openFacet_measurable N b i)
  have he (i) {x} (hx : x ∈ openFacet N b i) : f x = AcuteSets.tangentRadius N b i (hne i) x := by
    unfold f
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hx _
    · intro j _ hji
      exact indicator_of_notMem (fun h : x ∈ openFacet N b j => (hx.2 j hji).ne h.1) _
    · simp
  have hU : MeasurableSet (⋃ i, openFacet N b i) := MeasurableSet.iUnion (openFacet_measurable N b)
  have hae : ∀ᵐ x ∂surfaceLaw (halfspaceBody N b), x ∈ ⋃ i, openFacet N b i := by
    rw [ae_iff]
    change surfaceLaw (halfspaceBody N b) (⋃ i, openFacet N b i)ᶜ = 0
    rw [surfaceLaw, Measure.smul_apply, smul_eq_mul,
      boundary_area N b hn hN hb hp hc B hB _ hU.compl]
    suffices (∑ i, volume (facetPoint (B i) (b i) ⁻¹' (⋃ j, openFacet N b j)ᶜ ∩
        facetBase N b i (B i))) = 0 by rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    have hem : facetPoint (B i) (b i) ⁻¹' (⋃ j, openFacet N b j)ᶜ ∩ facetBase N b i (B i) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun z hz => hz.1 (mem_iUnion.mpr ⟨i, hz.2⟩)
    rw [hem, measure_empty]
  have hfe : tangentRadius (halfspaceBody N b) =ᵐ[surfaceLaw (halfspaceBody N b)] f := by
    filter_upwards [hae] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (radius_on_facet N b hN i (hne i) hi).trans (he i hi).symm
  refine ⟨⟨f, hf, hfe⟩, ?_⟩
  rw [Measure.map_congr hfe]
  ext1 V hV
  rw [Measure.map_apply hf hV, surfaceLaw, Measure.smul_apply,
    boundary_area N b hn hN hb hp hc B hB _ (hf hV), radiusLaw,
    Measure.smul_apply, Measure.finsetSum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hg := (facetRadius_continuous N b i (hne i) (B i)).measurable
  rw [Measure.map_apply hg hV, Measure.restrict_apply (hg hV)]
  congr 1
  ext z
  by_cases hz : z ∈ facetBase N b i (B i)
  · have heq : f (facetPoint (B i) (b i) z) = facetRadius N b i (hne i) (B i) z :=
      he i hz
    simp only [mem_inter_iff, mem_preimage, heq]
  · simp [hz]

theorem facets (hn : 1 ≤ n) (W : EquivE (n+1)) {r : ℝ} (hr : 0 < r)
    {S : Finset (Vec (n+1))} (hfull : (interior (AcuteSets.hull S)).Nonempty)
    (ha : area (secondBody W r S) univ = volume (secondBody W r S)) :
    ∃ m : ℕ, ∃ N : Fin (m+1) → Vec (n+1), ∃ b : Fin (m+1) → ℝ,
    ∃ B : Fin (m+1) → Frame n, (∀ i, ‖N i‖ = 1) ∧ (∀ i, B i 0 = N i) ∧
      (∀ i, 0 < b i) ∧ Function.Injective (fun i => (N i, b i)) ∧
      secondBody W r S = halfspaceBody N b ∧ IsCompact (halfspaceBody N b) ∧
      0 < volume.real (halfspaceBody N b) ∧ facetArea N b B = volume.real (halfspaceBody N b) ∧
      (∀ i, (positiveCoeffs N i).Nonempty) := by
  obtain ⟨m, N, b, hN, hp, hc⟩ := secondBody_unit_halfspaces W hr hfull
  have hcpt : IsCompact (halfspaceBody N b) := hc ▸ secondBody_compact W r
  obtain ⟨ε, hε, hball⟩ := secondBody_center_ball W hr hfull
  rw [hc] at hball ha
  have hb := halfspace_threshold_positive N b hN hε hball
  have hne : (halfspaceBody N b).Nonempty := ⟨0, hball (mem_ball_self hε)⟩
  have hpos : 0 < volume.real (halfspaceBody N b) := ENNReal.toReal_pos
    ((isOpen_ball.measure_pos volume ⟨0, mem_ball_self hε⟩).trans_le (measure_mono hball)).ne'
    hcpt.measure_ne_top
  choose B hB using fun i => exists_directional_basis (hN i)
  refine ⟨m, N, b, B, hN, hB, hb, hp, hc, hcpt, hpos, ?_,
    positiveCoeffs_nonempty N b hN hcpt hne⟩
  rw [boundary_area N b hn hN hb hp hcpt B hB univ MeasurableSet.univ] at ha
  simp only [preimage_univ, univ_inter] at ha
  rw [measureReal_def, ← ha, ENNReal.toReal_sum (fun i _ => facetBase_finite N b hcpt i (B i))] <;> rfl

theorem exterior_ray {C : Set (Vec (n+1))}
    (hex : ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ exteriorDistanceLaw C = volume.withDensity g ∧
      g ≤ᵐ[(volume : Measure ℝ)] expExteriorDensity) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (∀ᵐ s ∂rayMeasure, g s ≤ ENNReal.ofReal (Real.exp s)) ∧
      ((mu C).restrict Cᶜ).map (fun x => Metric.infDist x C) = rayMeasure.withDensity g := by
  obtain ⟨g, hg, he, hle⟩ := hex
  refine ⟨g, hg, ?_, ?_⟩
  · apply ae_restrict_of_ae
    filter_upwards [hle] with s hs
    apply hs.trans
    by_cases h : s ∈ Ioi (0:ℝ)
    · rw [expExteriorDensity, indicator_of_mem h]
    · rw [expExteriorDensity, indicator_of_notMem h]
      exact zero_le
  · have hgi : g =ᵐ[(volume : Measure ℝ)] (Ici (0:ℝ)).indicator g := by
      filter_upwards [hle] with s hs
      by_cases h : s ∈ Ici (0:ℝ)
      · rw [indicator_of_mem h]
      · have h' : s ∉ Ioi (0:ℝ) := fun hpos => h (le_of_lt hpos)
        rw [expExteriorDensity, indicator_of_notMem h'] at hs
        rw [indicator_of_notMem h]
        exact nonpos_iff_eq_zero.mp hs
    rw [mu, Measure.restrict_smul, rayMeasure, ← withDensity_indicator measurableSet_Ici,
      ← withDensity_congr_ae hgi]
    exact he

end Surface

theorem lemma_4_2 (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d))
    (hp : Packing S M T C) (v : ℝ) (hv : 0 ≤ v) :
    (∫ y, tangentRadius C y ∂(surfaceLaw C)) = 1 ∧
    (∫ y, min (tangentRadius C y) v ∂(surfaceLaw C)) ≥ 1 - Real.exp (-v) ∧
    (radiusTail C v).toReal ≥ 1 - v ∧
    ((mu C).restrict (interior C)).map (fun x => Metric.infDist x (frontier C)) =
      rayMeasure.withDensity (radiusTail C) ∧
    (∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (∀ᵐ s ∂rayMeasure, g s ≤ ENNReal.ofReal (Real.exp s)) ∧
      ((mu C).restrict Cᶜ).map (fun x => Metric.infDist x C) = rayMeasure.withDensity g) := by
  have hd := hp.1.1
  cases d with
  | zero => omega
  | succ n =>
    have hn : 1 ≤ n := by omega
    obtain ⟨F, r, hr, _, hfull, _, _, hC⟩ := packing_coordinates hp
    have ha := hp.2.2.2
    rw [← hC] at ha
    obtain ⟨m, N, b, B, hN, hB, hb, hinj, he, hc, hpos, hA, hne⟩ :=
      Surface.facets hn F.symm hr hfull ha
    rw [← hC, he]
    obtain ⟨hmean, ht⟩ := actual_radius_estimates N b hN hc hpos hinj hne B hB hA
    obtain ⟨hmin, htail⟩ := ht v hv
    obtain ⟨hm, hpush⟩ := Surface.radius_push N b hn hN hb hinj hc B hB hne
    have htail' : radiusTail (halfspaceBody N b) = fun s => radiusLaw N b hne B (Set.Ici s) := by
      funext s
      rw [← hpush, Measure.map_apply_of_aemeasurable hm measurableSet_Ici] <;> rfl
    have hm1 : Continuous (fun r : ℝ => r) := continuous_id
    have hm2 : Continuous (fun r : ℝ => min r v) := continuous_id.min continuous_const
    rw [← hpush, integral_map hm hm1.aestronglyMeasurable] at hmean
    rw [← hpush, integral_map hm hm2.aestronglyMeasurable] at hmin
    refine ⟨hmean, hmin, ?_, ?_, Surface.exterior_ray
      (actual_exterior_distance_density N b hN hc hb hpos hinj B hB hA)⟩
    · rw [htail']
      exact htail
    · have hint := actual_interior_distance_density N b hN hc hpos hinj hne B hB hA
      rw [mu, Measure.restrict_smul,
        Measure.restrict_congr_set (body_interior_ae hc (halfspaceBody_convex N b)).symm,
        htail', rayMeasure, ← withDensity_indicator measurableSet_Ici]
      exact hint

namespace Transport

variable {n : ℕ}

theorem hit_eq (C : Set (Vec (n+1))) (t : ℝ) (x : Vec (n+1)) :
    hit C t x = hitProbability C t x := by
  have hg : standardGaussian (n+1) = ProbabilityTheory.stdGaussian (Vec (n+1)) :=
    ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin (n+1))
  rw [hitProbability, hg] <;> rfl

theorem heat_eq (C : Set (Vec (n+1))) (t : ℝ) : heatEntry C t = heat C t := by
  unfold heatEntry heat
  simp_rw [hit_eq]
  rfl

theorem weighted_eq {S : Finset (Vec (n+1))} {T : Vec (n+1) →ₗ[ℝ] Vec (n+1)}
    {C : Set (Vec (n+1))} (F : EquivE (n+1)) (r : ℝ)
    (hm : ∀ x, secondMap F.symm r (F x) = T x) (hc : secondBody F.symm r (pts F S) = C)
    (t : ℝ) : arrowHeat F.symm r (pts F S) t = weightedHeat S T C t := by
  unfold arrowHeat weightedHeat AcuteSets.endpointMass endpointMass
  simp_rw [hc, ← arrow_map F r hm hc, Finset.card_map, hit_eq]
  rfl

theorem rho_eq (F : EquivE (n+1)) (S : Finset (Vec (n+1))) :
    packingRho (pts F S) = mass S := by simp [packingRho, mass, pts]

theorem gain_eq {C : Set (Vec (n+1))} {ν : Measure ℝ}
    (hm : AEMeasurable (tangentRadius C) (surfaceLaw C))
    (hpush : (surfaceLaw C).map (tangentRadius C) = ν)
    {ρ t : ℝ} (hρ : 1/2 ≤ ρ) (ht : 0 < t) (h : ℝ) :
    combinedGain ν ρ t h =
      ∫ f in (1/2 : ℝ)..ρ, outerGain C t h (beta f) + innerGain C t h (beta f) := by
  have ho : Antitone (fun η : ℝ => normalQ ((h+η)/t)) := by
    intro x y hxy
    exact normalQ_antitone (div_le_div_of_nonneg_right (by linarith : h+x ≤ h+y) ht.le)
  have hi : Monotone (fun η : ℝ => normalQ ((h-η)/t)) := by
    intro x y hxy
    exact normalQ_antitone (div_le_div_of_nonneg_right (by linarith : h-y ≤ h-x) ht.le)
  have ho' : Continuous (fun z : ℝ => ∫ η in (0:ℝ)..z, normalQ ((h+η)/t)) :=
    intervalIntegral.continuous_primitive (fun _ _ => ho.intervalIntegrable) 0
  have hi' : Continuous (fun z : ℝ => ∫ η in (0:ℝ)..z, normalQ ((h-η)/t)) :=
    intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0
  unfold combinedGain
  apply intervalIntegral.integral_congr_Ioo_of_le hρ
  intro f hf
  have hβ : apertureBeta f = beta f := by
    unfold apertureBeta betaZ betaV beta
    rw [Transport.spread_eq, Transport.secondSpread_eq _ (by linarith [hf.1])]
  change outGainReal ν t h (apertureBeta f) + inGainReal ν t h (apertureBeta f) =
    outerGain C t h (beta f) + innerGain C t h (beta f)
  rw [hβ, ← hpush]
  have h₁ : Continuous (fun r : ℝ => ∫ η in (0:ℝ)..(beta f * r), normalQ ((h+η)/t)) :=
    ho'.comp (continuous_const.mul continuous_id)
  have h₂ : Continuous (fun r : ℝ =>
      ∫ η in (0:ℝ)..(min h (beta f * max (r-h) 0)), normalQ ((h-η)/t)) :=
    hi'.comp (continuous_const.min (continuous_const.mul
      ((continuous_id.sub continuous_const).max continuous_const)))
  rw [outGainReal, inGainReal, integral_map hm h₁.aestronglyMeasurable,
    integral_map hm h₂.aestronglyMeasurable]
  rfl

end Transport

theorem proposition_5_1 (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d))
    (hp : Packing S M T C) (t : ℝ) (ht : 0 < t) :
    mass S * heat C t - weightedHeat S T C t ≤
      2 * (1 - mass S) * (1 + t / 5) + t ^ 2 / 16 := by
  have hd := hp.1.1
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨F, r, hr, hac, hfull, _, hm, hC⟩ := packing_coordinates hp
    have ha := hp.2.2.2
    rw [← hC] at ha
    obtain ⟨m, N, b, B, hN, hB, hb, hinj, he, _, hpos, hA, _⟩ :=
      Surface.facets (by omega) F.symm hr hfull ha
    have hu := heat_upper_literal F.symm hr hac hfull N b B hN hb hinj hB he
      (by rw [he]; exact hpos) hA ht
    rw [rho_eq, hC, heat_eq, weighted_eq F r hm hC] at hu
    exact hu

theorem proposition_6_1 (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d))
    (hp : Packing S M T C) (hrho : 1999 / 2000 ≤ mass S)
    (t h : ℝ) (ht : 0 < t) (hh : 0 < h) :
    mass S * heat C t - weightedHeat S T C t ≥
      (∫ f in (1 / 2 : ℝ)..(mass S), outerGain C t h (beta f) + innerGain C t h (beta f)) -
        densityError t h := by
  have hd := hp.1.1
  cases d with
  | zero => omega
  | succ n =>
    have hn : 1 ≤ n := by omega
    obtain ⟨F, r, hr, hac, hfull, hcov, hm, hC⟩ := packing_coordinates hp
    have ha := hp.2.2.2
    rw [← hC] at ha
    obtain ⟨m, N, b, B, hN, hB, hb, hinj, he, hc, hpos, hA, hne⟩ :=
      Surface.facets hn F.symm hr hfull ha
    have hl := heat_lower_literal F.symm hn hac hfull hcov (by rw [rho_eq]; exact hrho)
      hr N b hN he hne (by rw [he]; exact hpos) hb hinj B hB hA ht hh
    rw [rho_eq, hC, heat_eq, weighted_eq F r hm hC] at hl
    obtain ⟨hR, hpush⟩ := Surface.radius_push N b hn hN hb hinj hc B hB hne
    have hG := gain_eq hR hpush (show 1/2 ≤ mass S by linarith) ht h
    rw [← he, hC] at hG
    rw [hG] at hl
    exact hl

end PalomarQ20
