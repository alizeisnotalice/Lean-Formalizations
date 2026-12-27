module

public import Mathlib
public import Solution.Bounds
public import Solution.CrossTransfer
public import Gilbert.AxialSquared
public import Gilbert.CrowdedLevels
public import Gilbert.SphereEmpiricalLimit

/-! # Branching degrees in the Gilbert–Steiner problem
Statement targets for Hexagon 2612.08064v1. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Classical Topology RealInnerProductSpace

namespace PalomarGilbertSteiner

variable {d n : ℕ}

/-- Mass at zero-based level r, corresponding to level r+1 in the paper. -/
def weight (r : ℕ) : ℝ := (Nat.cast (2:ℕ) : ℝ)⁻¹ ^ (r + 1)

/-- Total mass of one representative per level from r through M−1. -/
def tail (M r : ℕ) : ℝ := ∑ j ∈ Finset.Ico r M, weight j

/-- The smaller fraction of the two pieces of a split level. -/
def fraction (t : ℝ) : ℝ := min t (1 - t)

open GS.Levels

/-- Moving to the next level halves its mass. -/
private lemma weight_step (i : ℕ) : weight (i + 1) = weight i / 2 := by
  unfold weight
  rw [pow_succ, div_eq_mul_inv, Nat.cast_ofNat]

/-- The mass label of a level uniquely determines its index. -/
private lemma distinct_weights (M : ℕ) :
    Function.Injective (fun i : Fin M => weight i.val) := by
  intro i j h
  have h' := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ ≠ 1) (show (2 : ℝ)⁻¹ ^ (i.val + 1) =
      (2 : ℝ)⁻¹ ^ (j.val + 1) from h)
  exact Fin.ext (Nat.add_right_cancel h')

/-- The list and interval descriptions of the same finite geometric tail. -/
private lemma tail_map (M n r : ℕ) (h : r + n = M) (f : ℝ → ℝ) :
    ((ladder n (weight r)).map f).sum = ∑ i ∈ Finset.Ico r M, f (weight i) := by
  induction n generalizing r with
  | zero =>
    have hr : r = M := by omega
    subst r
    simp [ladder]
  | succ n ih =>
    rw [ladder, List.map_cons, List.sum_cons, ← weight_step,
      ih (r + 1) (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega : r < M)]

/-- Sums over the dyadic list are sums over the finite set of level indices. -/
private lemma ladder_index (M : ℕ) (f : ℝ → ℝ) :
    ((ladder M (1 / 2)).map f).sum = ∑ i : Fin M, f (weight i.val) := by
  rw [show (1 / 2 : ℝ) = weight 0 by norm_num [weight],
    tail_map M M 0 (by omega), Nat.Ico_zero_eq_range]
  exact (Fin.sum_univ_eq_sum_range (fun i => f (weight i)) M).symm

/-- Every element of the dyadic list is represented by an admissible level. -/
private lemma ladder_member (M : ℕ) (x : ℝ) (h : x ∈ ladder M (1 / 2)) :
    ∃ i : Fin M, weight i.val = x := by
  have aux (n r : ℕ) (hr : r + n = M) (hx : x ∈ ladder n (weight r)) :
      ∃ i : Fin M, weight i.val = x := by
    induction n generalizing r with
    | zero => simp [ladder] at hx
    | succ n ih =>
      rw [ladder, ← weight_step] at hx
      rcases List.mem_cons.mp hx with he | ht
      · exact ⟨⟨r,by omega⟩,he.symm⟩
      · exact ih (r + 1) (by omega) ht
  exact aux M 0 (by omega) (by rw [show weight 0 = 1 / 2 by norm_num [weight]]; exact h)

/-- Axial coordinates telescope exactly into the increments of the tail powers. -/
private lemma axial_index (M : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    axial p f (ladder M (1 / 2)) =
      ∑ i : Fin M, (tail M i.val ^ p - tail M (i.val + 1) ^ p) * f (weight i.val) := by
  let g := fun i : ℕ => (tail M i ^ p - tail M (i + 1) ^ p) * f (weight i)
  have aux (n r : ℕ) (hr : r + n = M) :
      axial p f (ladder n (weight r)) = ∑ i ∈ Finset.Ico r M, g i := by
    induction n generalizing r with
    | zero =>
      have he : r = M := by omega
      subst r
      simp [axial, ladder]
    | succ n ih =>
      have ht : (ladder n (weight (r + 1))).sum = tail M (r + 1) := by
        simpa [tail] using tail_map M n (r+1) (by omega) id
      have hs : tail M r = weight r + tail M (r + 1) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega : r < M) weight
      rw [ladder, ← weight_step, axial, ht, ih (r + 1) (by omega),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : r < M)]
      dsimp only [g]
      rw [hs, add_comm (weight r), mul_comm (f (weight r))]
  rw [show (1 / 2 : ℝ) = weight 0 by norm_num [weight], aux M 0 (by omega),
    Nat.Ico_zero_eq_range]
  exact (Fin.sum_univ_eq_sum_range g M).symm

/-- Lemma 3.1. Both transverse deficits have uniform positive constants
for all choices of the number of levels and the selected fractions. -/
theorem axial_gap (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ (M : ℕ) (φ : Fin M → ℝ),
      (∀ r, 0 ≤ φ r ∧ φ r ≤ 1) →
      let Φ := ∑ r : Fin M, weight r.val * φ r
      let P := ∑ r : Fin M, (tail M r.val ^ p - tail M (r.val + 1) ^ p) * φ r
      δ * (∑ r : Fin M, weight r.val ^ p * fraction (φ r)) ≤ Φ ^ p - P ∧
      κ * (∑ r : Fin M, weight r.val * fraction (φ r)) ^ (2 * p) ≤ Φ ^ (2 * p) - P ^ 2 := by
  let δ₀ := GS.Levels.δ p
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ₀ := by
    have ha : 0 < 1 - p := by linarith
    unfold δ₀ GS.Levels.δ
    positivity
  refine ⟨δ₀, p * δ₀ / (2 * (1 + δ₀)), hδ, by positivity, ?_⟩
  intro M φ hφ
  let f := Function.extend (fun i : Fin M => weight i.val) φ (fun _ => 0)
  have ef (i : Fin M) : f (weight i.val) = φ i :=
    (distinct_weights M).extend_apply _ _ i
  have fr : ∀ x ∈ ladder M (1/2), f x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨i,rfl⟩ := ladder_member M x hx
    rw [ef]
    exact hφ i
  have a := dyadic_first_gap hp0 hp' M f fr
  have b := second_gap hp hp' f _ (ladder_admissible M (1/2) (by norm_num)).1 fr
  simp only [selected, defect, ladder_index, axial_index, ef] at a b
  dsimp only
  exact ⟨le_sub_iff_add_le'.mpr a, b⟩

/-- A signed sum of s distinct unit vectors from a level of K/2 underlying vectors,
satisfying the signed-sum estimate of Section 3. -/
def SignedSum (q K s : ℕ) (C₀ : ℝ) (Z : Space q) : Prop :=
  (∃ (v : Fin (K / 2) → Space q) (I : Finset (Fin (K / 2))) (ε : Fin (K / 2) → ℝ),
    (∀ i, ‖v i‖ = 1) ∧ I.card = s ∧ (∀ i ∈ I, |ε i| = 1) ∧ Z = ∑ i ∈ I, ε i • v i) ∧
  ‖Z‖ ≤ C₀ * (Real.sqrt s + (s : ℝ) / Real.sqrt q * Real.sqrt (Real.log (Real.exp 1 * K / s)))

/-- Lemma 3.2. For any fixed absolute signed-sum constant the size threshold and
small prefactor work uniformly in the transverse dimension and number of levels. -/
theorem signed_sum (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1)
    (C₀ η : ℝ) (hc : 0 < C₀) (he : 0 < η) :
    ∃ (s₀ : ℕ) (b₀ : ℝ), 1 ≤ s₀ ∧ 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∀ (q M : ℕ), 1 ≤ q →
      let K := 2 * ⌊b * D q p / 2⌋₊
      ∀ (s : Fin M → ℕ) (Z : Fin M → Space q),
        (∀ r, (s r = 0 ∨ s₀ ≤ s r) ∧ SignedSum q K (s r) C₀ (Z r)) →
        (∑ r : Fin M, weight r.val ^ p * ‖Z r‖) ≤ η * (∑ r : Fin M, weight r.val * s r) ^ p := by
  obtain ⟨S,b₀,hS,hb₀,H⟩ := GS.Levels.uniform_transverse hp hp' hc he
  refine ⟨⌈S⌉₊,b₀,?_,hb₀,?_⟩
  · exact Nat.ceil_pos.mpr hS
  intro b hb hbb q M hq
  let K := 2 * ⌊b * D q p / 2⌋₊
  dsimp only
  intro s Z hZ
  have hs (i : Fin M) : s i ≤ K := by
    obtain ⟨v,I,ε,hv,hI,_,_⟩ := (hZ i).2.1
    have hi : I.card ≤ K / 2 := by
      have H : I.card ≤ ⌊b * D q p / 2⌋₊ := by simpa using (Finset.card_le_univ I)
      dsimp [K]
      omega
    omega
  have hz (i : Fin M) (hi : s i = 0) : ‖Z i‖ = 0 := by
    have h := (hZ i).2.2
    rw [hi] at h
    exact le_antisymm (by simpa using h) (norm_nonneg _)
  by_cases hpos : ∃ i, 0 < s i
  · obtain ⟨j,hj⟩ := hpos
    have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (hj.trans_le (hs j))
    have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    have hD : 0 < D q p := Real.rpow_pos_of_pos hq' _
    have hkb : (K : ℝ) ≤ b₀ * (q : ℝ) ^ (1 / (2 * (1 - p))) := by
      have ht := Nat.floor_le (by positivity : 0 ≤ b * D q p / 2)
      change ((2 * ⌊b * D q p / 2⌋₊ : ℕ) : ℝ) ≤ b₀ * D q p
      push_cast
      linarith [mul_le_mul_of_nonneg_right hbb hD.le]
    let Y := ∑ i : Fin M, weight i.val * s i
    have hY : 0 < Y := by
      refine Finset.sum_pos' (fun i _ => ?_) ⟨j,Finset.mem_univ _,?_⟩
      · unfold weight
        positivity
      · unfold weight
        positivity
    let S' := Function.extend (fun i : Fin M => weight i.val)
      (fun i => (s i : ℝ)) (fun _ => 0)
    let Z' := Function.extend (fun i : Fin M => weight i.val)
      (fun i => ‖Z i‖) (fun _ => 0)
    have es (i : Fin M) : S' (weight i.val) = (s i : ℝ) :=
      (distinct_weights M).extend_apply _ _ i
    have ez (i : Fin M) : Z' (weight i.val) = ‖Z i‖ :=
      (distinct_weights M).extend_apply _ _ i
    have t := H (x := 1/2) (by norm_num) hY hK hq' hkb M S' Z'
    have hr : ∀ x ∈ ladder M (1/2), S' x ∈ Set.Icc (0 : ℝ) K := by
      intro x hx
      obtain ⟨i,rfl⟩ := ladder_member M x hx
      rw [es]
      exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (hs i)⟩
    have hb' : ∀ x ∈ ladder M (1/2), S' x = 0 ∨ S ≤ S' x := by
      intro x hx
      obtain ⟨i,rfl⟩ := ladder_member M x hx
      rw [es]
      rcases (hZ i).1 with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr ((Nat.le_ceil S).trans (Nat.cast_le.mpr h))
    have hm : ∀ x ∈ ladder M (1/2), x * S' x ≤ Y := by
      intro x hx
      obtain ⟨i,rfl⟩ := ladder_member M x hx
      rw [es]
      unfold Y
      exact Finset.single_le_sum (f := fun r : Fin M => weight r.val * s r)
        (fun r _ => by unfold weight; positivity) (Finset.mem_univ i)
    have hu : ∀ x ∈ ladder M (1/2), Z' x ≤ C₀ * (Real.sqrt (S' x) +
        S' x * Real.sqrt (1 + Real.log (K / S' x)) / Real.sqrt q) := by
      intro x hx
      obtain ⟨i,rfl⟩ := ladder_member M x hx
      rw [es,ez]
      by_cases hi : s i = 0
      · simp [hz i hi,hi]
      have hi' : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
      have hl : Real.log (Real.exp 1 * K / s i) = 1 + Real.log (K / (s i : ℝ)) := by
        rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (div_ne_zero hK.ne' hi'), Real.log_exp]
      have h : ‖Z i‖ ≤ C₀ * (Real.sqrt (s i) + (s i : ℝ) / Real.sqrt q *
          Real.sqrt (Real.log (Real.exp 1 * K / s i))) := (hZ i).2.2
      rw [hl,div_mul_eq_mul_div] at h
      exact h
    have result := t hr hb' hm hu
    simpa only [ladder_index, ez, Y] using result
  · have hs0 (i : Fin M) : s i = 0 := Nat.eq_zero_of_not_pos (fun hi => hpos ⟨i,hi⟩)
    have hz0 (i : Fin M) : ‖Z i‖ = 0 := hz i (hs0 i)
    simp only [hz0, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg he.le (Real.rpow_nonneg (Finset.sum_nonneg
      (fun i _ => by unfold weight; positivity)) _)

/-- The unit sphere in transverse dimension q. -/
abbrev Sphere (q : ℕ) := Metric.sphere (0 : Space q) 1

/-- Uniform probability measure on the unit sphere for positive q. -/
def uniform (q : ℕ) : Measure (Sphere q) :=
  let σ := (volume : Measure (Space q)).toSphere
  (σ Set.univ)⁻¹ • σ

/-- Positive part of a centered, scaled directional observation. -/
def observation {q : ℕ} (v : Space q) (b : ℝ) (w : Space q) : ℝ :=
  max (Real.sqrt q * (∑ j : Fin q, v.ofLp j * w.ofLp j) - b) 0

lemma observation_inner {q : ℕ} (v : Space q) (b : ℝ) (w : Space q) :
    observation v b w = max (Real.sqrt q * ⟪v,w⟫ - b) 0 := by
  unfold observation
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,star_trivial,mul_comm]

/-- Probability of the simultaneous estimate for all directions and thresholds.
Each independent sample contributes both itself and its antipode. -/
def empiricalProbability (q n : ℕ) (B ξ : ℝ) : ℝ :=
  let μ := Measure.pi (fun _ : Fin (n / 2) => uniform q)
  (μ {w | ∀ (v : Space q) (b : ℝ), ‖v‖ = 1 → |b| ≤ B →
      (∑ i, (observation v b (w i) + observation v b (-(w i : Space q)))) / n ≤
       (∫ z : Sphere q, observation v b z ∂uniform q) + ξ}).toReal

/-- Lemma 4.2. For even superpolynomial sample sizes the uniform empirical
positive-part estimate holds with probability tending to one. -/
theorem empirical_positive_part (q n : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hn : ∀ i, Even (n i)) (hg : Tendsto (fun i => Real.log (n i) / Real.log (q i)) atTop atTop)
    (B ξ : ℝ) (hb : 0 < B) (hx : 0 < ξ) :
    Tendsto (fun i => empiricalProbability (q i) (n i) B ξ) atTop (𝓝 1) := by
  let k := fun i => n i / 2
  have hn' (i : ℕ) : (n i : ℝ) = 2 * (k i : ℝ) := by
    have he : n i = 2 * k i := by
      obtain ⟨a,ha⟩ := hn i
      unfold k
      omega
    exact_mod_cast he
  have hlog : Tendsto (fun i => Real.log (2 * (k i : ℝ)) / Real.log (q i)) atTop atTop := by
    simpa only [hn'] using hg
  apply (GS.SphericalEmpirical.empirical_antipodal_sphere_limit q k hq hlog hb hx).congr
  intro i
  change (Measure.pi (fun _ : Fin (k i) => uniform (q i))
    (GS.SphericalEmpirical.empiricalGoodAntipodal (q i) (k i) B ξ)).toReal =
      empiricalProbability (q i) (n i) B ξ
  unfold empiricalProbability
  dsimp only
  apply congrArg (fun E : Set (Fin (k i) → Sphere (q i)) =>
    (Measure.pi (fun _ : Fin (k i) => uniform (q i)) E).toReal)
  ext w
  simp only [GS.SphericalEmpirical.empiricalGoodAntipodal, Set.mem_setOf_eq, observation_inner,
    Fintype.sum_prod_type, Fintype.sum_bool, Bool.true_eq, if_true, Bool.false_eq_true, if_false, hn']
  constructor
  · intro h v b hv hbb
    exact h v hv b hbb
  · intro h v hv b hbb
    exact h v b hv hbb

end PalomarGilbertSteiner
