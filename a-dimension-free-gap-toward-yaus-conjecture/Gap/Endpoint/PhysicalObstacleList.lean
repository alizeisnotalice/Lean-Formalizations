module

public import Gap.Endpoint.ObstacleMarkerRetention

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection Geometry InnerProductSpace
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Choose the two true weak obstacles for a finite list of physical masks.
Both signs share one smoothing parameter, one cutoff threshold and the
same pointwise derivative bound. -/
theorem exists_paired_round_obstacles (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (I : Finset ℕ) (q qX : ℕ → RoundDomain n) (K : ℕ → ℝ)
    (hK : ∀ i ∈ I, 0 ≤ K i)
    (hqX : ∀ i ∈ I, weightedH2Value p (qX i) = weightedH2X p h.1.continuous s (q i))
    (hq : ∀ i ∈ I, ⟪weightedH2L p A h.2.1.continuous (q i),weightedH2Value p (q i)⟫_ℝ ≤ K i)
    (hq' : ∀ i ∈ I, ⟪weightedH2L p A h.2.1.continuous (qX i),weightedH2Value p (qX i)⟫_ℝ ≤ K i)
    (hX : ∀ i ∈ I, ‖weightedH2X p h.1.continuous s (q i)‖^2 ≤ K i) :
    let Z := obstacleZ p h s ε
    let V := weightedH2Value p
    let B := graphDefectPair p h.2.1.continuous
    ∃ up un : ℕ → RoundDomain n, ∀ i ∈ I,
      (∀ᵐ x ∂weighted ρ, max
        (obstacleY p h ε (up i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (q i)) x)
        (Z (up i) x-Z (q i) x) = 0) ∧
      (∀ᵐ x ∂weighted ρ, max
        (obstacleY p h ε (un i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (-q i)) x)
        (Z (un i) x-Z (-q i) x) = 0) ∧
      (∀ᵐ x ∂weighted ρ, 0 ≤ Z (q i-up i) x) ∧
      (∀ᵐ x ∂weighted ρ, 0 ≤ Z (-q i-un i) x) ∧
      ‖V (q i-up i)‖^2+‖V (-q i-un i)‖^2 ≤ 2*B (q i) (q i)+34*Real.sqrt ε*K i := by
  classical
  let Z := obstacleZ p h s ε
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let B := graphDefectPair p h.2.1.continuous
  have hPos (i : ℕ) (hi : i ∈ I) := exists_round_obstacle_defect_budget hn p h hs hε hε₁
    (hK i hi) (q i) (qX i) (hqX i hi) (hq i hi) (hq' i hi) (hX i hi)
  have hNeg (i : ℕ) (hi : i ∈ I) := exists_round_obstacle_defect_budget hn p h hs hε hε₁
    (hK i hi) (-q i) (-qX i)
    (by simp only [map_neg,hqX i hi])
    (by simpa only [map_neg,inner_neg_left,inner_neg_right,neg_neg] using hq i hi)
    (by simpa only [map_neg,inner_neg_left,inner_neg_right,neg_neg] using hq' i hi)
    (by simpa only [map_neg,norm_neg] using hX i hi)
  choose up hup using hPos
  choose un hun using hNeg
  let uP i := if hi : i ∈ I then up i hi else 0
  let uN i := if hi : i ∈ I then un i hi else 0
  refine ⟨uP,uN,?_⟩
  intro i hi
  simp only [uP,uN,dite_eq_left hi]
  obtain ⟨hP,_,hPz,hPe⟩ := hup i hi
  obtain ⟨hN,_,hNz,hNe⟩ := hun i hi
  refine ⟨hP,hN,hPz,hNz,?_⟩
  have hE (u : RoundDomain n) : 0 ≤ ⟪L u,V u⟫_ℝ := by
    rw [real_inner_comm]
    exact (weighted_value_pair_nonneg hn p h hs.le u).1
  have hNsymm : B (-q i) (-q i) = B (q i) (q i) := by
    simp only [B,graphDefectPair,map_neg,inner_neg_left,inner_neg_right,neg_neg]
  change _ ≤ B (q i) (q i) + _ at hPe
  change _ ≤ B (-q i) (-q i) + _ at hNe
  rw [hNsymm] at hNe
  linarith only [hPe,hNe,hE (q i-up i hi),hE (-q i-un i hi),
    mul_nonneg hs.le (sq_nonneg ‖(q i-up i hi).val.2.1‖),
    mul_nonneg hs.le (sq_nonneg ‖(-q i-un i hi).val.2.1‖)]

/-- The squared norm on the actual physical L² space written as an
extended nonnegative integral. -/
theorem weighted_L2_square_lintegral {μ : Measure (Amb n)} (f : Lp ℝ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (f x^2) ∂μ) = ENNReal.ofReal (‖f‖^2) := by
  have hEq := lp_norm_sq_eq_of_ae f (⇑f) EventuallyEq.rfl
  simp only [Real.norm_eq_abs,sq_abs] at hEq
  rw [hEq,ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)]

/-- On the true central mask interval, the exact errors used by (P:10)
are charged to the actual mass part of (C:8) and the two (P:7) masses. -/
theorem physical_marker_error_on_band (p : RoundDensityBounds ρ) (a : Amb n → ℝ) (i : ℕ)
    (z q up un : RoundDomain n)
    (hz : ⇑(weightedH2Value p z) =ᵐ[(weighted ρ).restrict
      {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}] a) :
    let V := weightedH2Value p
    let k := amplitudeLevel i
    let E x := |V q x-a x/k|+V (q-up) x+V (-q-un) x
    ENNReal.ofReal k^2*(∫⁻ x in {x | a x ∈ Ico k (2*k)}, ENNReal.ofReal ((E x)^2) ∂weighted ρ) ≤
      3*(ENNReal.ofReal (‖V (k • q-z)‖^2)+ENNReal.ofReal k^2*
        (ENNReal.ofReal (‖V (q-up)‖^2)+ENNReal.ofReal (‖V (-q-un)‖^2))) := by
  let V := weightedH2Value p
  let k := amplitudeLevel i
  let E x := |V q x-a x/k|+V (q-up) x+V (-q-un) x
  let B := {x | a x ∈ Ico k (2*k)}
  let τ := weighted ρ
  let d := V (k • q-z)
  let ep := V (q-up)
  let em := V (-q-un)
  have hk : 0 < k := amplitudeLevel_pos i
  have hD : d =ᵐ[τ] fun x => k*V q x - V z x := by
    dsimp only [d]
    rw [map_sub,map_smul]
    filter_upwards [Lp.coeFn_sub (k • V q) (V z), Lp.coeFn_smul k (V q)] with x hx hSmul
    change (k • V q-V z) x = k*V q x-V z x
    rw [hx, Pi.sub_apply,hSmul]
    rfl
  have hK : ENNReal.ofReal k^2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hDom : ∀ᵐ x ∂τ.restrict B, (ENNReal.ofReal k)^2*ENNReal.ofReal ((E x)^2) ≤
      3*(ENNReal.ofReal (d x^2)+(ENNReal.ofReal k)^2*(ENNReal.ofReal (ep x^2)+ENNReal.ofReal (em x^2))) := by
    filter_upwards [ae_restrict_of_ae (s := B) hD,hz] with x hx hy
    change d x = k*V q x-V z x at hx
    rw [hy] at hx
    have heq : k*E x = |d x|+k*ep x+k*em x := by
      unfold E
      rw [hx]
      have he : k*V q x-a x = k*(V q x-a x/k) := by field_simp [hk.ne']
      rw [he,abs_mul,abs_of_pos hk]
      ring
    have hQ : (k*E x)^2 ≤ 3*(d x^2+k^2*(ep x^2+em x^2)) := by
      rw [heq]
      nlinarith only [sq_abs (d x),sq_nonneg (|d x|-k*ep x),sq_nonneg (|d x|-k*em x),
        sq_nonneg (k*ep x-k*em x)]
    have h2 : (ENNReal.ofReal k)^2*ENNReal.ofReal ((E x)^2) = ENNReal.ofReal ((k*E x)^2) := by
      rw [← ENNReal.ofReal_pow hk.le,← ENNReal.ofReal_mul (sq_nonneg _),mul_pow]
    rw [h2,← (show ENNReal.ofReal (3:ℝ) = (3:ℝ≥0∞) by norm_num),
      ← ENNReal.ofReal_pow hk.le, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    exact ENNReal.ofReal_le_ofReal hQ
  have hdM : Measurable (fun x => ENNReal.ofReal (d x^2)) :=
    ((Lp.stronglyMeasurable d).measurable.pow_const _).ennreal_ofReal
  have hpM : Measurable (fun x => ENNReal.ofReal (ep x^2)) :=
    ((Lp.stronglyMeasurable ep).measurable.pow_const _).ennreal_ofReal
  have hnM : Measurable (fun x => ENNReal.ofReal (em x^2)) :=
    ((Lp.stronglyMeasurable em).measurable.pow_const _).ennreal_ofReal
  change ENNReal.ofReal k^2*(∫⁻ x in B, ENNReal.ofReal ((E x)^2) ∂τ) ≤
      3*(ENNReal.ofReal (‖d‖^2)+ENNReal.ofReal k^2*(ENNReal.ofReal (‖ep‖^2)+ENNReal.ofReal (‖em‖^2)))
  rw [← lintegral_const_mul' _ _ hK]
  apply (lintegral_mono_ae hDom).trans
  apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
  have hSumM : Measurable (fun x => ENNReal.ofReal (ep x^2)+ENNReal.ofReal (em x^2)) := hpM.add hnM
  rw [lintegral_const_mul' _ _ (by simp : (3:ℝ≥0∞) ≠ ∞),lintegral_add_left hdM,
    lintegral_const_mul _ hSumM,lintegral_add_left hpM,weighted_L2_square_lintegral d,
    weighted_L2_square_lintegral ep,weighted_L2_square_lintegral em]

end YauGap.Endpoint
