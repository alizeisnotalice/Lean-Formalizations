module

public import R551.Factor
public import R551.GramPhase
public import R551.CompactHierarchy
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace R551

open scoped InnerProductSpace

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The finite list consisting of the first coordinates followed by the first observations. -/
def gramFamily (e h : Nat → E) (m N : Nat) : Fin m ⊕ Fin N → E :=
  Sum.elim (fun i => e i) (fun i => h i)

/-- The finite Euclidean vector of coordinate entries. -/
def coordinates {m : Nat} (a : Fin m → ℂ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 a

private theorem continuous_coordinates (m : Nat) :
    Continuous (coordinates : (Fin m → ℂ) → EuclideanSpace ℂ (Fin m)) :=
  PiLp.continuous_toLp _ _

/-- The admissible pairs of finite coordinate and measurement vectors. -/
def GramAdmissible (e h : Nat → E) (m N : Nat) (τ : ℝ)
    (a b : Fin m ⊕ Fin N → ℂ) : Prop :=
  gramFeasible (gramFamily e h m N) a ∧ gramFeasible (gramFamily e h m N) b ∧
    ∀ j : Fin N, ‖‖a (Sum.inr j)‖ - ‖b (Sum.inr j)‖‖ ≤ τ

/-- The Euclidean phase distance between the two low-coordinate vectors. -/
def gramObjective {m N : Nat} (a b : Fin m ⊕ Fin N → ℂ) : ℝ :=
  phaseDistance (coordinates (a ∘ Sum.inl)) (coordinates (b ∘ Sum.inl))

/-- The value of the finite Gram optimisation. -/
def gramValue (e h : Nat → E) (m N : Nat) (τ : ℝ) : ℝ :=
  sSup {r | ∃ a b, GramAdmissible e h m N τ a b ∧ r = gramObjective a b}

private def weakBallSet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Set (E → ℂ) :=
  ((↑) : (E →L[ℂ] ℂ) → E → ℂ) '' Metric.closedBall 0 1

private abbrev WeakBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  ↥(weakBallSet E)

private instance weakBallCompact : CompactSpace (WeakBall E) :=
  isCompact_iff_compactSpace.mp (ContinuousLinearMap.isCompact_image_coe_closedBall
    (0 : E →L[ℂ] ℂ) 1)

private def weakPoint (x : E) (hx : ‖x‖ ≤ 1) : WeakBall E :=
  ⟨InnerProductSpace.toDual ℂ E x,
    ⟨InnerProductSpace.toDual ℂ E x, (by simpa [Metric.mem_closedBall, dist_zero_right] using hx),
      rfl⟩⟩

private theorem weakPoint_surjective (p : WeakBall E) :
    ∃ (x : E) (hx : ‖x‖ ≤ 1), weakPoint x hx = p := by
  obtain ⟨ℓ, hℓ, heq⟩ := p.property
  let x := (InnerProductSpace.toDual ℂ E).symm ℓ
  have hx : ‖x‖ ≤ 1 := by simpa [x] using (show ‖ℓ‖ ≤ 1 by simpa [Metric.mem_closedBall, dist_zero_right] using hℓ)
  refine ⟨x, hx, Subtype.ext ?_⟩
  simpa [weakPoint, x] using heq

private def evaluate (u : E) (p : WeakBall E) : ℂ := star (p.val u)

private theorem continuous_evaluate (u : E) : Continuous (evaluate u : WeakBall E → ℂ) :=
  Complex.continuous_conj.comp ((continuous_apply u).comp continuous_subtype_val)

private theorem evaluate_weakPoint (u x : E) (hx : ‖x‖ ≤ 1) :
    evaluate u (weakPoint x hx) = ⟪u, x⟫_ℂ := by
  simp only [evaluate, weakPoint]
  exact inner_conj_symm _ _

private def weakObservation (h : Nat → E) (j : Nat) : C(WeakBall E, ℝ) :=
  ⟨fun p => ‖evaluate (h j) p‖, (continuous_evaluate (h j)).norm⟩

private def weakValues (e h : Nat → E) (m N : Nat)
    (p : WeakBall E) (i : Fin m ⊕ Fin N) : ℂ :=
  evaluate (gramFamily e h m N i) p

private def weakGap (e : Nat → E) (m : Nat) : C(WeakBall E × WeakBall E, ℝ) :=
  ⟨fun p => phaseDistance
    (coordinates (fun i : Fin m => evaluate (e i) p.1))
    (coordinates (fun i : Fin m => evaluate (e i) p.2)),
    continuous_phaseDistance.comp
      (((continuous_coordinates m).comp (continuous_pi fun i : Fin m =>
        (continuous_evaluate (e i)).comp continuous_fst)).prodMk
       ((continuous_coordinates m).comp (continuous_pi fun i : Fin m =>
        (continuous_evaluate (e i)).comp continuous_snd)))⟩

private theorem weakGap_eq (e h : Nat → E) (m N : Nat) (p : WeakBall E × WeakBall E) :
    weakGap e m p = gramObjective (weakValues e h m N p.1) (weakValues e h m N p.2) := rfl

private theorem admissible_iff_exists (e h : Nat → E) (m N : Nat) (τ : ℝ)
    (a b : Fin m ⊕ Fin N → ℂ) :
    GramAdmissible e h m N τ a b ↔
    ∃ p : WeakBall E × WeakBall E, a = weakValues e h m N p.1 ∧
      b = weakValues e h m N p.2 ∧
      ∀ j < N, ‖weakObservation h j p.1 - weakObservation h j p.2‖ ≤ τ := by
  simp only [GramAdmissible, gramFeasible_iff_signal]
  constructor
  · rintro ⟨⟨x, hx, ha⟩, ⟨y, hy, hb⟩, hc⟩
    have ha' : a = weakValues e h m N (weakPoint x hx) :=
      funext fun i => (ha i).trans (evaluate_weakPoint _ x hx).symm
    have hb' : b = weakValues e h m N (weakPoint y hy) :=
      funext fun i => (hb i).trans (evaluate_weakPoint _ y hy).symm
    refine ⟨(weakPoint x hx, weakPoint y hy), ha', hb', fun j hj => ?_⟩
    subst a
    subst b
    exact hc ⟨j, hj⟩
  · rintro ⟨⟨p, q⟩, rfl, rfl, hc⟩
    obtain ⟨x, hx, rfl⟩ := weakPoint_surjective p
    obtain ⟨y, hy, rfl⟩ := weakPoint_surjective q
    exact ⟨⟨x, hx, fun _ => evaluate_weakPoint _ x hx⟩,
      ⟨y, hy, fun _ => evaluate_weakPoint _ y hy⟩, fun j => hc j j.isLt⟩

/-- For nonnegative tolerance the finite Gram optimum is attained. -/
theorem gramValue_attained (e h : Nat → E) (m N : Nat) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ a b, GramAdmissible e h m N τ a b ∧ gramValue e h m N τ = gramObjective a b ∧
      ∀ c d, GramAdmissible e h m N τ c d → gramObjective c d ≤ gramValue e h m N τ := by
  let s : Set (WeakBall E × WeakBall E) :=
    ⋂ j : Nat, ⋂ (_ : j < N), {p | ‖weakObservation h j p.1 - weakObservation h j p.2‖ ≤ τ}
  have hs : IsClosed s := by
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (((weakObservation h j).continuous.comp continuous_fst).sub
      ((weakObservation h j).continuous.comp continuous_snd)).norm continuous_const
  have h0 : s.Nonempty := by
    have hp : ‖(0 : E)‖ ≤ 1 := by simp
    refine ⟨(weakPoint 0 hp, weakPoint 0 hp), ?_⟩
    simp only [s, Set.mem_iInter, Set.mem_setOf_eq]
    intro j hj
    simpa using hτ
  obtain ⟨p, hp, hmax⟩ := hs.isCompact.exists_isMaxOn h0 (weakGap e m).continuous.continuousOn
  let a := weakValues e h m N p.1
  let b := weakValues e h m N p.2
  have hab := (admissible_iff_exists e h m N τ a b).mpr
    ⟨p, rfl, rfl, by simpa only [s, Set.mem_iInter, Set.mem_setOf_eq] using hp⟩
  have hbound (c d : Fin m ⊕ Fin N → ℂ) (hcd : GramAdmissible e h m N τ c d) :
      gramObjective c d ≤ gramObjective a b := by
    obtain ⟨q, rfl, rfl, hq⟩ := (admissible_iff_exists e h m N τ c d).mp hcd
    have hq' : q ∈ s := by simpa only [s, Set.mem_iInter, Set.mem_setOf_eq] using hq
    exact hmax hq'
  have heq : gramValue e h m N τ = gramObjective a b := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨a, b, hab, rfl⟩, by rintro _ ⟨c, d, hcd, rfl⟩; exact hbound c d hcd⟩
  exact ⟨a, b, hab, heq, fun c d hcd => (hbound c d hcd).trans_eq heq.symm⟩

/-- Injectivity of the countable observations modulo one scalar of norm one. -/
def RetrievesPhase (h : Nat → E) : Prop :=
  ∀ x y : E, (∀ j : Nat, ‖⟪h j, x⟫_ℂ‖ = ‖⟪h j, y⟫_ℂ‖) →
    ∃ z : ℂ, ‖z‖ = 1 ∧ x = z • y

private theorem weakGap_zero_of_sameAll {h : Nat → E} (hh : RetrievesPhase h)
    (e : Nat → E) (m : Nat) (p : WeakBall E × WeakBall E)
    (hp : p ∈ SameAll (weakObservation h)) : weakGap e m p = 0 := by
  obtain ⟨x, hx, hpx⟩ := weakPoint_surjective p.1
  obtain ⟨y, hy, hpy⟩ := weakPoint_surjective p.2
  have hp' : p = (weakPoint x hx, weakPoint y hy) := Prod.ext hpx.symm hpy.symm
  subst p
  simp only [SameAll, Set.mem_iInter, Set.mem_setOf_eq] at hp
  have heq (j : Nat) : ‖⟪h j, x⟫_ℂ‖ = ‖⟪h j, y⟫_ℂ‖ := by
    simpa [weakObservation, evaluate_weakPoint] using hp j
  obtain ⟨z, hz, hxy⟩ := hh x y heq
  apply (phaseDistance_eq_zero_iff _ _).mpr
  refine ⟨z, hz, ?_⟩
  change coordinates (fun i : Fin m => evaluate (e i) (weakPoint x hx)) =
    z • coordinates (fun i : Fin m => evaluate (e i) (weakPoint y hy))
  simp only [evaluate_weakPoint]
  have hcoeff : (fun i : Fin m => ⟪e i, x⟫_ℂ) = z • (fun i : Fin m => ⟪e i, y⟫_ℂ) := by
    funext i
    simp [hxy, inner_smul_right]
  unfold coordinates
  change (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm _ =
    z • (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm _
  rw [hcoeff, map_smul]

/-- Injectivity forces all fixed-coordinate Gram optima to tend to zero. -/
theorem gramValue_tendsto_zero {h : Nat → E} (hh : RetrievesPhase h) (e : Nat → E) (m : Nat) :
    Tendsto (fun N : Nat => gramValue e h m N (1 / (N : ℝ))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hev := compact_reciprocal_detection (weakObservation h) (weakGap e m) ε
    (fun p hp => (weakGap_zero_of_sameAll hh e m p hp).trans_lt hε)
  filter_upwards [hev] with N hN
  obtain ⟨a, b, hab, heq, _⟩ := gramValue_attained e h m N
    (show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity)
  obtain ⟨p, rfl, rfl, hp⟩ := (admissible_iff_exists e h m N _ a b).mp hab
  rw [heq, Real.dist_eq, sub_zero, ← weakGap_eq]
  rw [abs_of_nonneg (show 0 ≤ weakGap e m p from phaseDistance_nonneg _ _)]
  exact hN p hp

/-- A single global phase follows from arbitrarily accurate finite coordinate phases. -/
theorem phase_of_coordinate_close (e : HilbertBasis Nat ℂ E) (x y : E)
    (h : ∀ m : Nat, 0 < m → ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ j < m, ‖⟪e j, x⟫_ℂ - z * ⟪e j, y⟫_ℂ‖ ≤ 1 / (m : ℝ)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ x = z • y := by
  let t (N : Nat) : Set ℂ :=
    Metric.sphere 0 1 ∩ ⋂ j : Nat, ⋂ (_ : j < N + 1),
      {z | ‖⟪e j, x⟫_ℂ - z * ⟪e j, y⟫_ℂ‖ ≤ 1 / ((N + 1 : Nat) : ℝ)}
  have hclosed (N : Nat) : IsClosed (t N) := by
    apply Metric.isClosed_sphere.inter
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (continuous_const.sub (continuous_id.mul continuous_const)).norm
      continuous_const
  have hsubset (N : Nat) : t (N + 1) ⊆ t N := by
    intro z hz
    simp only [t, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq] at hz ⊢
    refine ⟨hz.1, fun j hj => (hz.2 j (Nat.lt_succ_of_lt hj)).trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ (N + 1))
  have hnonempty (N : Nat) : (t N).Nonempty := by
    obtain ⟨z, hz, hc⟩ := h (N + 1) (Nat.succ_pos _)
    refine ⟨z, ?_⟩
    simpa [t, Metric.mem_sphere, dist_zero_right, hz, Set.mem_iInter] using hc
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t hsubset hnonempty ((isCompact_sphere (0 : ℂ) 1).of_isClosed_subset (hclosed 0)
      Set.inter_subset_left) hclosed
  have hm (N : Nat) := Set.mem_iInter.mp hz N
  simp only [t, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq] at hm
  refine ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using (hm 0).1, ?_⟩
  apply e.repr.injective
  ext j
  rw [e.repr_apply_apply, e.repr_apply_apply, inner_smul_right]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hlim : Tendsto (fun N : Nat => 1 / ((N + 1 : Nat) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop j] with N hN
  exact (hm N).2 j (Nat.lt_succ_of_le hN)

private theorem retrievesPhase_of_gram_cuts (e : HilbertBasis Nat ℂ E) {h : Nat → E}
    (hc : ∀ m : Nat, 0 < m → ∃ N : Nat, m ≤ N ∧
      gramValue e h m N (1 / (N : ℝ)) < 1 / (m : ℝ)) : RetrievesPhase h := by
  have unit (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
      (hxy : ∀ j : Nat, ‖⟪h j, x⟫_ℂ‖ = ‖⟪h j, y⟫_ℂ‖) :
      ∃ z : ℂ, ‖z‖ = 1 ∧ x = z • y := by
    apply phase_of_coordinate_close e x y
    intro m hm
    obtain ⟨N, _, hN⟩ := hc m hm
    let a (i : Fin m ⊕ Fin N) := ⟪gramFamily e h m N i, x⟫_ℂ
    let b (i : Fin m ⊕ Fin N) := ⟪gramFamily e h m N i, y⟫_ℂ
    have hτ : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hab : GramAdmissible e h m N (1 / (N : ℝ)) a b := by
      refine ⟨(gramFeasible_iff_signal _ _).mpr ⟨x, hx, fun _ => rfl⟩,
        (gramFeasible_iff_signal _ _).mpr ⟨y, hy, fun _ => rfl⟩, fun j => ?_⟩
      simpa [a, b, gramFamily, hxy] using hτ
    obtain ⟨_, _, _, _, hmax⟩ := gramValue_attained e h m N hτ
    have hgap := (hmax a b hab).trans_lt hN
    obtain ⟨z, hz, hphase⟩ := phaseDistance_attained
      (coordinates (a ∘ Sum.inl)) (coordinates (b ∘ Sum.inl))
    refine ⟨z, hz, fun j hj => ?_⟩
    exact (PiLp.norm_apply_le
      (coordinates (a ∘ Sum.inl) - z • coordinates (b ∘ Sum.inl)) ⟨j, hj⟩).trans
        (hphase.symm.trans_le hgap.le)
  intro x y hxy
  let M : ℝ := max 1 (max ‖x‖ ‖y‖)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let r : ℂ := ((1 / M : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero hM.ne')
  have hrn : ‖r‖ = 1 / M := by
    dsimp [r]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM)]
  have hscale (v : E) (hv : ‖v‖ ≤ M) : ‖r • v‖ ≤ 1 := by
    rw [norm_smul, hrn, one_div_mul_eq_div]
    exact (div_le_iff₀ hM).mpr (by simpa using hv)
  obtain ⟨z, hz, hzy⟩ := unit (r • x) (r • y)
    (hscale x ((le_max_left _ _).trans (le_max_right _ _)))
    (hscale y ((le_max_right _ _).trans (le_max_right _ _)))
    (fun j => by simp only [inner_smul_right, norm_mul, hxy])
  refine ⟨z, hz, ?_⟩
  apply (smul_right_injective E hr)
  simpa [smul_comm z r y] using hzy

/-- The exact strict finite Gram hierarchy in Theorem `gramtheorem`. -/
theorem gram_hierarchy (e : HilbertBasis Nat ℂ E) (h : Nat → E) :
    RetrievesPhase h ↔ ∀ m : Nat, 0 < m → ∃ N : Nat, m ≤ N ∧
      gramValue e h m N (1 / (N : ℝ)) < 1 / (m : ℝ) := by
  refine ⟨fun hh m hm => ?_, retrievesPhase_of_gram_cuts e⟩
  have ht := Metric.tendsto_nhds.mp (gramValue_tendsto_zero hh e m)
    (1 / (m : ℝ)) (by positivity)
  obtain ⟨N, hN, hlt⟩ := ((eventually_ge_atTop m).and ht).exists
  exact ⟨N, hN, (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hlt)⟩

end R551
