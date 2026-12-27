module

public import Mathlib
public import R367.ActualCompleteAux

/-!
# Critical growth in orthonormal Strichartz estimates on the line

The statements of Peng, Tang and Zheng, Hexagon 2612.07573v1.
The Fourier transform here uses ordinary frequency, so the symbol of the
second derivative is minus four pi squared times the frequency squared.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal ComplexConjugate

namespace PalomarR367

/-- The complex Hilbert space of initial data on the real line. -/
abbrev Signal := Lp ℂ 2 (volume : Measure ℝ)

/-- The unimodular symbol for the free Schrödinger evolution at time t. -/
def phase (t ξ : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (-4 * Real.pi ^ 2 * t * ξ ^ 2) * Complex.I)

/-- Free evolution exp(it ∂²) on all of L², using the Plancherel transform. -/
def evolve (t : ℝ) (f : Signal) : Signal :=
  let g : Signal := 𝓕 f
  let u : ℝ → ℂ := fun ξ => phase t ξ * g ξ
  have hc : Continuous (phase t) :=
    ((Complex.continuous_ofReal.comp ((continuous_id.pow 2).const_mul (-4 * Real.pi ^ 2 * t))).mul
      continuous_const).cexp
  have hu : MemLp u 2 (volume : Measure ℝ) :=
    (Lp.memLp g).of_le (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (Filter.Eventually.of_forall (fun ξ => le_of_eq
        ((norm_mul (phase t ξ) (g ξ)).trans
          ((congrArg (fun c : ℝ => c * ‖g ξ‖)
            (Complex.norm_exp_ofReal_mul_I (-4 * Real.pi ^ 2 * t * ξ ^ 2))).trans
            (one_mul ‖g ξ‖)))))
  𝓕⁻ (hu.toLp u)

/-- Density for a finite family and arbitrary complex coefficients. -/
def density {N : ℕ} (f : Fin N → Signal) (a : Fin N → ℂ) (t x : ℝ) : ℂ :=
  ∑ j, a j * ((‖evolve t (f j) x‖ ^ 2 : ℝ) : ℂ)

/-- Space essential supremum at each time followed by the extended L² time norm. -/
def mixedNorm {N : ℕ} (f : Fin N → Signal) (a : Fin N → ℂ) : ℝ≥0∞ :=
  (∫⁻ t : ℝ, (eLpNormEssSup (density f a t) volume) ^ 2) ^ (1 / 2 : ℝ)

/-- The finite coefficient norm at exponent β. -/
def coeffNorm {N : ℕ} (β : ℝ) (a : Fin N → ℂ) : ℝ :=
  (∑ j, ‖a j‖ ^ β) ^ (1 / β)

/-- The sharp constant at fixed length, by homogeneity on the coefficient unit ball. -/
def best (β : ℝ) (N : ℕ) : ℝ≥0∞ :=
  sSup {r | ∃ (f : Fin N → Signal) (a : Fin N → ℂ),
    Orthonormal ℂ f ∧ coeffNorm β a ≤ 1 ∧ r = mixedNorm f a}

/-- The supremum of the sharp constants over all positive lengths. -/
def allLengths (β : ℝ) : ℝ≥0∞ := ⨆ N : ℕ, best β (N + 1)

/-- Two-sided comparison at scale s with positive constants supplied by the theorem. -/
def comparable (c C : ℝ) (r : ℝ≥0∞) (s : ℝ) : Prop :=
  ENNReal.ofReal (c * s) ≤ r ∧ r ≤ ENNReal.ofReal (C * s)

/-- The minimum scale, explicitly omitting the infinite entry when β equals two. -/
def growth (β : ℝ) (N : ℕ) : ℝ :=
  let L := Real.sqrt (Real.log (1 + (N : ℝ)))
  if β = 2 then L else min L (1 / Real.sqrt (2 - β))

set_option maxHeartbeats 1800000

/-- The two Plancherel extensions agree because they agree on the dense Schwartz class. -/
theorem fourierAgreement :
    R367F.actualFourierL2 = Lp.fourierTransformₗᵢ ℝ ℂ := by
  apply LinearIsometryEquiv.ext
  intro f
  refine R367F.actualSchwartz_dense.induction_on f
    (isClosed_eq R367F.actualFourierL2.continuous (Lp.fourierTransformₗᵢ ℝ ℂ).continuous) ?_
  intro g
  change R367F.actualFourierL2 (R367F.schwartzEmbed g) = 𝓕 (g.toLp 2 volume)
  rw [R367F.actualFourierL2_on_schwartz, SchwartzMap.toLp_fourier_eq]
  rfl

/-- Conjugation of the evaluation feature gives exactly the physical symbol. -/
theorem phaseAgreement (t : ℝ) : phase t = R367.multiplier 0 t := by
  funext ξ
  unfold phase R367.multiplier R367.schrFeature R367.timePhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The mixed norm is invariant under the choice of the jointly measurable representative. -/
theorem mixedAgreement {N : ℕ} (f : Fin N → Signal) (a : Fin N → ℂ) :
    mixedNorm f a = R367.mixedNorm (R367.physicalDensity f a) := by
  have he (g : Signal) : ∀ᵐ t : ℝ ∂volume,
      (fun x => R367.physicalEvolution g (t,x)) =ᵐ[volume] evolve t g := by
    filter_upwards [R367.physicalEvolution_ae_fixed_time g] with t ht
    rw [fourierAgreement] at ht
    have heq : evolve t g = (Lp.fourierTransformₗᵢ ℝ ℂ).symm
        (R367.frequencyTime 0 t (by norm_num) (Lp.fourierTransformₗᵢ ℝ ℂ g)) := by
      unfold evolve R367.frequencyTime
      apply congrArg (Lp.fourierTransformₗᵢ ℝ ℂ).symm
      apply MemLp.toLp_congr
      filter_upwards with ξ
      rw [phaseAgreement]
      rfl
    rw [heq]
    exact ht
  have h : ∀ᵐ t : ℝ ∂volume, ∀ j : Fin N,
      (fun x => R367.physicalEvolution (f j) (t,x)) =ᵐ[volume] evolve t (f j) :=
    ae_all_iff.2 fun j => he (f j)
  unfold mixedNorm R367.mixedNorm
  congr 1
  apply lintegral_congr_ae
  filter_upwards [h] with t ht
  apply congrArg (fun r : ℝ≥0∞ => r ^ 2)
  apply essSup_congr_ae
  filter_upwards [ae_all_iff.2 ht] with x hx
  change ‖density f a t x‖ₑ = R367.physicalDensity f a (t,x)
  have hx' (j : Fin N) : R367.physicalEvolution (f j) (t,x) = evolve t (f j) x := hx j
  simp only [density, R367.physicalDensity, hx']

/-- Every unit-ball value lies below the infimum of admissible constants. -/
theorem bestUpper {β : ℝ} (hb : 0 < β) (N : ℕ) : best β N ≤ R367.CβN β N := by
  refine sSup_le ?_
  rintro r ⟨f,a,hf,ha,rfl⟩
  rw [mixedAgreement]
  have h := (R367.physicalAdmissible_iff β N _).2 (R367.least_CβN_admissible hb N) f hf a
  refine h.trans (mul_le_of_le_one_right (by exact bot_le) ?_)
  exact (ENNReal.ofReal_le_ofReal ha).trans_eq ENNReal.ofReal_one

/-- A normalized nonnegative packet test is a point of the physical coefficient unit ball. -/
theorem packetTest {N : ℕ} {β : ℝ} (a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hn : R367.finCoeffNorm β a = 1) :
    ENNReal.ofReal (R367.lowerPacketConst *
      ∑ j, a j * ((j.val : ℝ) + 1) ^ (-(1/2 : ℝ))) ≤ best β N := by
  apply (R367.actual_packet_mixed_lower a ha).trans
  refine le_sSup ⟨fun j => R367F.actualFourierL2.symm (R367.packetFamily j),
    fun j => (a j : ℂ), R367.inverse_fourier_ON (R367.packetFamily_ON N), ?_, ?_⟩
  · change R367.complexCoeffNorm β (fun j => (a j : ℂ)) ≤ 1
    rw [R367.coeff_positive_eq_complex, hn]
  · rw [mixedAgreement, ← R367.positiveDensity_eq_complex R367.packetFamily a ha]
    apply congrArg R367.mixedNorm
    funext z
    simp only [R367.physicalDensity, R367.physicalEvolution, R367.complexDensity,
      LinearIsometryEquiv.apply_symm_apply]

/-- The normalized energy packets realize the full lower growth profile. -/
theorem bestLower {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hl : 3 / 2 ≤ β) (hu : β ≤ 2) :
    ENNReal.ofReal (R367.lowerFinal * R367.growthRate β N) ≤ best β N := by
  obtain ⟨a,ha,hn,hr⟩ := R367.energy_coeff_witness hN hl hu
  apply le_trans _ (packetTest a ha hn)
  apply ENNReal.ofReal_le_ofReal
  rw [R367.lowerFinal, mul_assoc]
  exact mul_le_mul_of_nonneg_left hr R367.lowerPacketConst_pos.le

/-- A one-coordinate packet test gives a lower bound at every positive exponent. -/
theorem bestLowerSmall {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hb : 0 < β) :
    ENNReal.ofReal R367.lowerPacketConst ≤ best β N := by
  letI : NeZero N := ⟨by omega⟩
  let a : Fin N → ℝ := fun j => if j = 0 then 1 else 0
  have ha (j) : 0 ≤ a j := by dsimp [a]; split_ifs <;> norm_num
  have hn : R367.finCoeffNorm β a = 1 := by
    have ht (j : Fin N) : |a j| ^ β = if j = 0 then 1 else 0 := by
      by_cases hj : j = 0 <;> simp [a,hj,Real.zero_rpow hb.ne']
    simp [R367.finCoeffNorm, ht]
  have ht (j : Fin N) : a j * ((j.val : ℝ) + 1) ^ (-(1/2 : ℝ)) =
      if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · subst j; simp [a]
    · simp [a,hj]
  have h := packetTest a ha hn
  simp_rw [ht] at h
  simpa using h

/-- A sufficiently long finite system attains the strict-range branch of the minimum. -/
theorem allLower {β : ℝ} (hl : 3 / 2 ≤ β) (hu : β < 2) :
    ENNReal.ofReal (R367.lowerFinal * (2 - β) ^ (-(1/2 : ℝ))) ≤ allLengths β := by
  obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp ((2 - β)⁻¹))
  have hlog : (2 - β)⁻¹ ≤ Real.log (1 + ((N + 1 : ℕ) : ℝ)) := by
    rw [← Real.log_exp ((2 - β)⁻¹)]
    exact Real.log_le_log (Real.exp_pos _) (by push_cast; linarith)
  have h := bestLower (N := N+1) (by omega) hl hu.le
  have hr : R367.growthRate β (N+1) = (2 - β) ^ (-(1/2 : ℝ)) := by
    rw [R367.growthRate,if_neg hu.ne,min_eq_right]
    rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hlog
  rw [hr] at h
  exact h.trans (le_iSup (fun n => best β (n + 1)) N)

/-- Theorem 1.1. Uniform finite-length growth, sharp blow-up over all lengths,
and the bounded lower range stated immediately after the theorem. -/
theorem sharpGrowth :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N : ℕ, 1 ≤ N → ∀ β : ℝ, 3 / 2 ≤ β → β ≤ 2 →
        comparable c C (best β N) (growth β N)) ∧
      (∃ b : ℝ, b < 2 ∧ ∀ β : ℝ, b < β → β < 2 →
        comparable c C (allLengths β) (1 / Real.sqrt (2 - β))) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ β : ℝ, 1 ≤ β → β ≤ 3 / 2 →
        comparable c C (best β N) 1) := by
  let c := min R367.lowerFinal R367.lowerPacketConst
  let C := max R367.upperFinal (R367.upperFinal * Real.sqrt 2)
  have hc : 0 < c := lt_min R367.lowerFinal_pos R367.lowerPacketConst_pos
  have hC : 0 < C := lt_of_lt_of_le R367.upperFinal_pos (le_max_left _ _)
  have hrate {β : ℝ} (hu : β ≤ 2) :
      1 / Real.sqrt (2 - β) = (2 - β) ^ (-(1/2 : ℝ)) := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
  refine ⟨c,C,hc,hC,?_,?_,?_⟩
  · intro N hN β hl hu
    have heq : growth β N = R367.growthRate β N := by
      simp only [growth, R367.growthRate, hrate hu]
    rw [heq]
    have hp := (R367.growthRate_pos hu hN).le
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hp)).trans
        (bestLower hN hl hu),
      (bestUpper (by linarith) N).trans (((R367.theorem_1_1 hN hl hu).2).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)))⟩
  · refine ⟨3 / 2, by norm_num, ?_⟩
    intro β hnear hu
    have hl : (3 / 2 : ℝ) ≤ β := hnear.le
    rw [hrate hu.le]
    have hp : 0 ≤ (2 - β) ^ (-(1/2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hupper : allLengths β ≤ R367.Cβ β :=
      iSup_mono (fun N => bestUpper (by linarith) (N + 1))
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hp)).trans
        (allLower hl hu),
      hupper.trans ((R367.theorem_1_1_asymptotic hl hu).2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)))⟩
  · intro N hN β hl hu
    unfold comparable
    rw [mul_one,mul_one]
    exact ⟨(ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
        (bestLowerSmall hN (by linarith)),
      (bestUpper (by linarith) N).trans ((R367.subcritical_upper hN hl hu).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)))⟩

/-- The spacetime Hilbert space in the kernel estimates. -/
abbrev SpaceTime := Lp ℂ 2 (volume : Measure (ℝ × ℝ))

/-- A bounded linear operator on the spacetime Hilbert space. -/
abbrev Operator := SpaceTime →L[ℂ] SpaceTime

/-- A complex-valued kernel on two copies of spacetime. -/
abbrev Kernel := (ℝ × ℝ) × (ℝ × ℝ) → ℂ

/-- The hypothesis of Section 2. The spatial square integral is finite for almost
every time, and its value w belongs to L² in time. -/
def kernelData (W : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (D : ℝ) (K : Kernel) : Prop :=
  0 ≤ D ∧ AEStronglyMeasurable W volume ∧ (∀ᵐ z : ℝ × ℝ ∂volume, 0 ≤ W z) ∧
  (∀ᵐ t : ℝ ∂volume, Integrable (fun x : ℝ => W (t, x) ^ 2) volume ∧
    w t = ∫ x : ℝ, W (t, x) ^ 2) ∧ MemLp w 2 volume ∧
  AEStronglyMeasurable K volume ∧
  ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂volume, ‖K p‖ ≤ D * W p.1 / Real.sqrt |p.1.1 - p.2.1| * W p.2

/-- Complex pairing integrand with the output tested by g. -/
def pairing (K : Kernel) (f g : SpaceTime) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  K p * f p.2 * conj (g p.1)

/-- A represents the absolutely convergent kernel form on the full Hilbert space. -/
def represents (K : Kernel) (A : Operator) : Prop :=
  ∀ f g : SpaceTime, Integrable (pairing K f g) volume ∧
    inner ℂ g (A f) = ∫ p, pairing K f g p

/-- Singular value number n+1 via approximation by operators of rank at most n.
Cardinal rank excludes infinite-dimensional ranges. -/
def singular (A : Operator) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ B : Operator, LinearMap.rank B.toLinearMap ≤ (n : Cardinal) ∧
    r = ‖A - B‖}

/-- The time L² norm of the squared spatial mass. -/
def massNorm (w : ℝ → ℝ) : ℝ := (eLpNorm w 2 volume).toReal

/-- Cardinal rank and the spanning-set approximation convention are equivalent. -/
theorem singularAgreement (A : Operator) (n : ℕ) :
    singular A n = R367.singularApprox A n := by
  have hr (B : Operator) :
      LinearMap.rank B.toLinearMap ≤ (n : Cardinal) ↔ R367.rankAtMost B n := by
    rw [R367.rankAtMost_iff_finrank]
    unfold LinearMap.rank
    constructor
    · intro h
      exact ⟨Module.finite_of_rank_le_nat h, Module.finrank_le_of_rank_le h⟩
    · rintro ⟨h,h'⟩
      letI := h
      rw [← Module.finrank_eq_rank]
      exact_mod_cast h'
  simp only [singular, R367.singularApprox, R367.approximationSet, hr]

/-- Realize an almost everywhere specified weight by a nonnegative measurable one,
identifying its spatial mass before constructing the operator. -/
theorem liftKernel {W : ℝ × ℝ → ℝ} {w : ℝ → ℝ} {D : ℝ} {K : Kernel}
    (h : kernelData W w D K) :
    ∃ A : R367.DispersiveKernel, A.D = D ∧ represents K A.operator ∧
      (R367.timeEnergy A.weight.w Set.univ).toReal = massNorm w ^ 2 := by
  obtain ⟨hd,hw,hpos,hs,hm,hk,hdom⟩ := h
  let W' : ℝ × ℝ → ℝ := fun z => |hw.mk W z|
  have hW' : Measurable W' := hw.measurable_mk.abs
  have hw' : W =ᵐ[volume] W' := by
    filter_upwards [hw.ae_eq_mk,hpos] with z hz hp
    change W z = |hw.mk W z|
    rw [← hz,abs_of_nonneg hp]
  have hwsec : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume, W (t,x) = W' (t,x) :=
    Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hw'
  have hmass : ∀ᵐ t : ℝ ∂volume,
      (∫⁻ x : ℝ, ENNReal.ofReal (W' (t,x) ^ 2)) = ENNReal.ofReal (w t) := by
    filter_upwards [hwsec,hs] with t ht hst
    rw [hst.2,ofReal_integral_eq_lintegral_ofReal hst.1
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have hw0 : ∀ᵐ t : ℝ ∂volume, 0 ≤ w t := by
    filter_upwards [hs] with t ht
    rw [ht.2]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hfin : (∫⁻ t : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal (W' (t,x) ^ 2)) ^ 2) ≠ ⊤ := by
    have hsq : (∫⁻ t : ℝ, ‖w t‖ₑ ^ 2) < ⊤ := by
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
        lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
          hm.eLpNorm_lt_top
    apply ne_of_eq_of_ne _ hsq.ne
    apply lintegral_congr_ae
    filter_upwards [hmass,hw0] with t ht hp
    rw [ht, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hp]
  let G : R367.GeneralKernelWeight := ⟨W',hW',fun _ => abs_nonneg _,hfin⟩
  let K' := hk.mk K
  have hk' : K =ᵐ[volume] K' := hk.ae_eq_mk
  have hfst : ∀ᵐ z ∂(R367.planarVol.prod R367.planarVol), W z.1 = W' z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hw'
  have hsnd : ∀ᵐ z ∂(R367.planarVol.prod R367.planarVol), W z.2 = W' z.2 :=
    Measure.quasiMeasurePreserving_snd.ae hw'
  let A : R367.DispersiveKernel := ⟨G,D,hd,K',hk.measurable_mk,by
    filter_upwards [hdom,hfst,hsnd,hk'] with z hz h1 h2 h3
    change ‖K' z‖ ≤ W' z.1 * ‖R367.majorantKernel D z‖ * W' z.2
    rw [← h1, ← h2, ← h3, R367.majorantKernel_norm D hd]
    rw [abs_sub_comm z.2.1 z.1.1]
    convert hz using 1
    ring⟩
  refine ⟨A,rfl,?_,?_⟩
  · intro f g
    have he : (fun z => A.A z * (star (g z.1) * f z.2)) =ᵐ[volume] pairing K f g := by
      filter_upwards [hk'] with z hz
      change K' z * (star (g z.1) * f z.2) = K z * f z.2 * conj (g z.1)
      rw [← hz,Complex.star_def]
      ring
    exact ⟨(A.integrable g f).congr he,(A.operator_pair g f).trans (integral_congr_ae he)⟩
  · change (R367.timeEnergy G.w Set.univ).toReal = _
    rw [← G.w_L2_energy, R367.GeneralKernelWeight.w_L2, Lp.norm_toLp]
    have he : G.w =ᵐ[volume] w := by
      filter_upwards [hmass,hw0] with t ht hp
      change (∫⁻ x : ℝ, ENNReal.ofReal (W' (t,x) ^ 2)).toReal = w t
      rw [ht,ENNReal.toReal_ofReal hp]
    have hn : eLpNorm (fun t => (G.w t : ℂ)) 2 volume = eLpNorm w 2 volume := by
      apply eLpNorm_congr_norm_ae G.w_memLp.aestronglyMeasurable hm.aestronglyMeasurable
      filter_upwards [he] with t ht
      rw [ht,Complex.norm_real]
    rw [hn,massNorm]

/-- Lemma 2.1. The kernel defines a compact operator with logarithmic squared
singular-value prefix bounds, uniformly in all data and lengths. -/
theorem compactKernelEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (D : ℝ) (K : Kernel),
      kernelData W w D K →
      ∃ A : Operator, represents K A ∧ IsCompactOperator A ∧ ∀ N : ℕ, 1 ≤ N →
        (∑ n ∈ Finset.range N, singular A n ^ 2) ≤
          C * D ^ 2 * massNorm w ^ 2 * Real.log (1 + (N : ℝ)) := by
  refine ⟨R367.operatorPrefixScalar, R367.operatorPrefixScalar_pos, ?_⟩
  intro W w D K h
  obtain ⟨A,hD,hrep,hE⟩ := liftKernel h
  refine ⟨A.operator,hrep,(R367.lemma_2_1 A).1,?_⟩
  intro N _
  simp only [singularAgreement]
  simpa only [hD,hE] using (R367.lemma_2_1 A).2 N


/-- Corollary 2.2. The full singular-value q-sum converges with the claimed
Schatten norm bound for every q in (2,3], for the same kernel operator. -/
theorem schattenEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (D : ℝ) (K : Kernel),
      kernelData W w D K →
      ∃ A : Operator, represents K A ∧ IsCompactOperator A ∧
        ∀ q : ℝ, 2 < q → q ≤ 3 → ∃ s : ℝ,
          HasSum (fun n : ℕ => singular A n ^ q) s ∧
          s ^ (1 / q) ≤ C * D * massNorm w / Real.sqrt (q - 2) := by
  have hp := R367.operatorPrefixScalar_pos
  refine ⟨Real.sqrt 3 * Real.sqrt R367.operatorPrefixScalar,by positivity,?_⟩
  intro W w D K h
  have hd := h.1
  obtain ⟨A,hD,hrep,hE⟩ := liftKernel h
  refine ⟨A.operator,hrep,(R367.lemma_2_1 A).1,?_⟩
  intro q hq hq'
  have hq0 : 0 < 1 / q := one_div_pos.mpr (by linarith)
  have hb := R367.corollary_2_2 A q hq hq'
  rw [hD,hE] at hb
  let F : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (R367.singularApprox A.operator n ^ q)
  have hfin : (∑' n, F n) ≠ ⊤ := by
    intro htop
    unfold F at htop
    rw [htop,ENNReal.top_rpow_of_pos hq0] at hb
    exact (not_lt_of_ge hb) ENNReal.ofReal_lt_top
  have hn (n : ℕ) : (F n).toReal = singular A.operator n ^ q := by
    rw [singularAgreement]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (R367.singularApprox_nonneg _ _) _)
  refine ⟨(∑' n, F n).toReal,?_,?_⟩
  · rw [ENNReal.tsum_toReal_eq (f := F) (fun _ => ENNReal.ofReal_ne_top)]
    simpa only [hn] using ENNReal.hasSum_toReal hfin
  · have hm : 0 ≤ massNorm w := ENNReal.toReal_nonneg
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul hp.le, Real.sqrt_sq hd,
      Real.sqrt_sq hm, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow] at hr
    rw [ENNReal.toReal_rpow]
    exact hr.trans_eq (by ring)

end PalomarR367

