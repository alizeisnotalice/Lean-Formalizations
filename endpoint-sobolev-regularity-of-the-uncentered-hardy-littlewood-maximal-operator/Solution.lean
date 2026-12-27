module

public import Mathlib
public import R132Data
public import R132Local
public import R132Receiver
public import R132Oscillation
public import R132VectorMeasure
public import R17.ActualWeakGradient
public import R17.OriginalTheorems
public import R17.ActualSignedHalfBands

public import R136.BVLipschitzPolar
public import R136.BVFiniteApproxReconstruct
public import R17.GeneralSingleScaleAllRadii

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal NNReal Classical

namespace PTZ.R132

variable {d : ℕ}
set_option maxHeartbeats 2400000

/-- Every interior-ball body supplies the compact geometry and the normal map in R17. -/
lemma body_model {ρ δ : ℝ} (hρ : 0 < ρ) {L : Set (Space d)} (h : Body ρ δ L) :
    ∃ K : R17.GeneralBody d ρ δ, K.body = L := by
  obtain ⟨hc, hv, hb, ⟨z, hz⟩, hn⟩ := h
  let N := fun x : Space d => if t : x ∈ frontier L then
    Classical.choose (hn x t).1.exists else 0
  have hN (x : Space d) (hx : x ∈ frontier L) : Inward L x (N x) := by
    simp only [N, dif_pos hx]
    exact Classical.choose_spec (hn x hx).1.exists
  have hin : closedBall z ρ ⊆ L := by
    rw [← closure_ball z hρ.ne']
    exact closure_minimal hz hc
  have he : eta d = R17.generalEta d := by
    unfold eta allowance R17.generalEta
    rw [div_div]
    congr 1
    ring
  refine ⟨⟨L, (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset hc hb,
    hv, hb, z, hin, N, ?_, ?_⟩, rfl⟩
  · intro x hx v h1 h2
    exact (hn x hx).1.unique ⟨h1,h2⟩ (hN x hx)
  · intro x hx w hw ha
    exact (hn x hx).2 (N x) (hN x hx) w hw (by rw [he]; exact ha)

/-- Cleaning an almost everywhere bounded kernel preserves every signed average. -/
lemma pair_model [Nonempty (Fin d)] {B ρ δ : ℝ} (hρ : 0 < ρ) {P : Pair d}
    (h : Body ρ δ P.1 ∧ Density B P.2) :
    ∃ T : R17.GeneralPair d (max B 0) ρ δ, T.L.body = P.1 ∧
      ∀ (g : Space d → ℝ) (x b : Space d) (r : ℝ),
        R17.pairValue T g x (r,b) = sample g P x b r := by
  obtain ⟨K,hK⟩ := body_model hρ h.1
  obtain ⟨hi,hm,hb⟩ := h.2
  obtain ⟨κ,hκ⟩ := R17.general_density_of_ae hi (hb.mono fun _ hy => hy.1)
    (hb.mono fun _ hy => hy.2.1.trans (le_max_left B 0)) (hb.mono fun _ hy => hy.2.2)
    hm (le_max_right B 0)
  refine ⟨⟨K,κ⟩, hK, ?_⟩
  intro g x b r
  change R17.kernelAvg κ g (x - r • b) r = _
  rw [R17.source_density_actual_average κ hκ]
  unfold sample
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_sub, show x - r • b + r • y = x + (r • y - r • b) by abel]

/-- Each clipped band contains its upper endpoint. Together they cover exactly [r₀,1]. -/
lemma band_cover {r₀ : ℝ} {N : ℕ} (hr : r₀ ∈ Ioc 0 1) (hn : LastLevel r₀ N) :
    (∀ k ∈ Icc 1 N, (radii r₀ k).Nonempty) ∧
    ∀ r ∈ Icc r₀ 1, ∃ k ∈ Icc 1 N, r ∈ radii r₀ k := by
  have hs (k : ℕ) : 0 < scale k := by unfold scale; positivity
  have step (k : ℕ) : 2 * scale (k+1) = scale k := by
    unfold scale
    rw [pow_succ]
    field_simp
  have cap (k : ℕ) : scale k ≤ 1 := by
    induction k with
    | zero => simp [scale]
    | succ k ih => linarith [step k, hs (k+1)]
  constructor
  · rintro (_ | k) ⟨hl,hu⟩
    · omega
    refine ⟨scale k, ⟨by linarith [step k,hs (k+1)], (step k).ge⟩, ?_, cap k⟩
    by_cases hk : k = 0
    · simpa [hk,scale] using hr.2
    · exact (hn.2.2 k (by omega) (by omega)).le
  · intro r hr'
    have ex : ∃ k : ℕ, 1 ≤ k ∧ scale k ≤ r := ⟨N,hn.1,hn.2.1.trans hr'.1⟩
    have hmin := Nat.find_spec ex
    have hbound := Nat.find_min' ex (show 1 ≤ N ∧ scale N ≤ r from ⟨hn.1,hn.2.1.trans hr'.1⟩)
    refine ⟨Nat.find ex, ⟨hmin.1,hbound⟩, ⟨hmin.2,?_⟩,hr'⟩
    have he : 2 * scale (Nat.find ex) = scale (Nat.find ex - 1) := by
      simpa only [Nat.sub_add_cancel hmin.1] using step (Nat.find ex - 1)
    rw [he]
    by_cases h : Nat.find ex = 1
    · rw [show Nat.find ex - 1 = 0 by omega]
      have h0 : scale 0 = 1 := by simp [scale]
      rw [h0]
      exact hr'.2
    · have h1 := hmin.1
      exact le_of_not_ge fun ht => Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
        ⟨by omega, ht⟩

/-- The extended supremum on a compact band is attained by the finite-family model. -/
lemma attained_band [Nonempty (Fin d)] {F : Set (Pair d)} [Fintype ↥F] [Nonempty ↥F]
    {B ρ δ : ℝ} (hρ : 0 < ρ) (T : ↥F → R17.GeneralPair d B ρ δ)
    (hT : ∀ P : ↥F, (T P).L.body = P.val.1 ∧ ∀ (g : Space d → ℝ) (x b : Space d) (r : ℝ),
      R17.pairValue (T P) g x (r,b) = sample g P.val x b r)
    {g : Space d → ℝ} (hg : Continuous g) {J : Set ℝ} (hc : IsCompact J) (hn : J.Nonempty)
    (x : Space d) : S F J g x = R17.generalFiniteBand T g J x := by
  have he : signedSup F J g x = (R17.generalFiniteBand T g J x : EReal) := by
    apply le_antisymm
    · refine iSup_le fun r => iSup_le fun hr => iSup_le fun P => iSup_le fun hp =>
        iSup_le fun b => iSup_le fun hb => EReal.coe_le_coe_iff.mpr ?_
      let i : ↥F := ⟨P,hp⟩
      change sample g i.val x b r ≤ _
      rw [← (hT i).2]
      exact R17.generalFiniteBand_ge_value T hg hc i x
        (p := (r,b)) ⟨hr, by rw [(hT i).1]; exact hb⟩
    · obtain ⟨i,⟨r,b⟩,⟨hr,hb⟩,hm⟩ :=
        R17.generalFiniteBand_exists_maximizer T hρ.le hg hc hn x
      rw [hm, (hT i).2]
      unfold signedSup
      exact le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le i.val
        (le_iSup_of_le i.property (le_iSup_of_le b (le_iSup_of_le
          (show b ∈ i.val.1 by rw [← (hT i).1]; exact hb) le_rfl)))))
  rw [S, he, EReal.toReal_coe]

/-- Conversion of the Bochner integral of length into the extended L¹ norm. -/
lemma l1_formula {E : Type} [NormedAddCommGroup E] {f : Space d → E}
    (h : Integrable f volume) :
    eLpNorm f 1 volume = ENNReal.ofReal (∫ x, ‖f x‖) := by
  rw [eLpNorm_one_eq_lintegral_eNorm h.1,ofReal_integral_norm_eq_lintegral_eNorm h]

/-- Proposition 5.1. The integral gradient bound is uniform in the lower radius,
the number of levels and the cardinality of the finite family. -/
theorem proposition_5_1 (hd : 2 ≤ d) (B ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Set (Pair d)) (g : Space d → ℝ) (r₀ : ℝ) (N : ℕ),
      Family B ρ δ F → F.Finite → Test g → r₀ ∈ Ioc 0 1 → LastLevel r₀ N →
      eLpNorm (gradient (finiteMax F r₀ N g)) 1 volume ≤
        ENNReal.ofReal C * eLpNorm (gradient g) 1 volume := by
  cases d with
  | zero => omega
  | succ n =>
    letI : Nonempty (Fin (n+1)) := ⟨0⟩
    obtain ⟨C,hC,hbound⟩ := R17.general_smooth_compact_interval_variation n hd
      (le_max_right B 0) hρ hδ
    refine ⟨C,hC,?_⟩
    intro F g r₀ N hF hf hg hr hn
    letI : Fintype ↥F := hf.fintype
    letI : Nonempty ↥F := hF.1.to_subtype
    choose T hT using fun P : ↥F => pair_model hρ (hF.2 P.val P.property)
    have hg1 : ContDiff ℝ 1 g := hg.1.of_le (by norm_num)
    have hc := hg.1.continuous
    have hJ : (Icc r₀ 1).Nonempty := ⟨r₀,le_rfl,hr.2⟩
    obtain ⟨hb,hu⟩ := band_cover hr hn
    have he : finiteMax F r₀ N g = R17.generalFiniteBand T g (Icc r₀ 1) := by
      funext x
      have hk (k : ℕ) (hk : k ∈ Icc 1 N) :
          S F (radii r₀ k) g x = R17.generalFiniteBand T g (radii r₀ k) x :=
        attained_band hρ T hT hc (isCompact_Icc.inter isCompact_Icc) (hb k hk) x
      unfold finiteMax
      apply le_antisymm
      · apply csSup_le ((show (Icc 1 N).Nonempty from ⟨1,le_rfl,hn.1⟩).image _)
        rintro _ ⟨k,hl,rfl⟩
        change S F (radii r₀ k) g x ≤ R17.generalFiniteBand T g (Icc r₀ 1) x
        rw [hk k hl]
        obtain ⟨i,p,hp,hval⟩ := R17.generalFiniteBand_exists_maximizer T hρ.le hc
          (show IsCompact (radii r₀ k) from isCompact_Icc.inter isCompact_Icc) (hb k hl) x
        rw [hval]
        exact R17.generalFiniteBand_ge_value T hc isCompact_Icc i x (p := p) ⟨hp.1.2,hp.2⟩
      · obtain ⟨i,p,hp,hval⟩ := R17.generalFiniteBand_exists_maximizer T hρ.le hc
          isCompact_Icc hJ x
        obtain ⟨k,hl,hrk⟩ := hu _ hp.1
        rw [hval]
        apply le_csSup_of_le ((Set.finite_Icc 1 N).image _).bddAbove (mem_image_of_mem _ hl)
        rw [hk k hl]
        exact R17.generalFiniteBand_ge_value T hc (isCompact_Icc.inter isCompact_Icc)
          i x (p := p) ⟨hrk,hp.2⟩
    rw [he]
    obtain ⟨K,hK⟩ := R17.smooth_compact_lipschitz hg1 hg.2
    have hL := R17.generalFiniteBand_lipschitz T hρ.le hK isCompact_Icc hJ
    have hS := R17.generalFiniteBand_compactSupport T hρ.le hc hg.2 isCompact_Icc hJ
      (Rmax := 1) zero_lt_one (fun _ ht => ⟨hr.1.trans_le ht.1,ht.2⟩)
    rw [l1_formula (R136.bv_gradient_compact_integrable hL hS),
      l1_formula (R136.bv_gradient_compact_integrable hK hg.2), ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hbound T g hg1 hg.2 r₀ 1 hr.1 hr.2)

/-- The aperture supremum commutes with conversion from the real average to the
extended nonnegative integral on every ball. -/
lemma maximal_eq {f : Space d → ℝ} (hf : Integrable f volume) (α : ℝ) (x : Space d) :
    maximal α f x = R136.posMax α (fun y => ENNReal.ofReal |f y|) x := by
  have avg (c : Space d) (r : ℝ) :
      ENNReal.ofReal (⨍ y in ball c r, |f y|) =
        R136.posBallAvg (fun y => ENNReal.ofReal |f y|) c r :=
    ofReal_setAverage hf.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun h => ?_
    rw [avg]
    exact R136.posAvg_le_max hr (by rwa [dist_eq_norm])
  · unfold R136.posMax R136.posApertureAvg
    refine iSup_le fun r => iSup_le fun c => ?_
    split_ifs with h
    · rw [← avg]
      exact le_iSup_of_le r <| le_iSup_of_le h.1 <| le_iSup_of_le c <|
        le_iSup_of_le (show ‖c - x‖ ≤ α * r by rw [← dist_eq_norm]; exact h.2) le_rfl
    · exact bot_le

/-- Evaluate a vector-valued Bochner integral of scalar multiples against a fixed vector. -/
lemma test_inner (a : Space d → ℝ) (b : Space d → Space d)
    (hi : Integrable (fun x => a x • b x) volume) (v : Space d) :
    inner ℝ (∫ x, a x • b x) v = ∫ x, a x * inner ℝ (b x) v := by
  let L : Space d →L[ℝ] ℝ := innerSL ℝ v
  rw [real_inner_comm]
  change L (∫ x, a x • b x) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,smul_eq_mul]
  change a x*inner ℝ v (b x) = a x*inner ℝ (b x) v
  rw [real_inner_comm v]

/-- Scalar tests in every direction are equivalent to the vector weak derivative identity. -/
lemma gradient_iff (f : Space d → ℝ) (H : Space d → Space d) :
    HasGradientL1 f H ↔ LocallyIntegrable f volume ∧ R17.WeakGradient f H := by
  have tests (hl : LocallyIntegrable f volume) (hi : Integrable H volume)
      (φ : Space d → ℝ) (hφ : Test φ) :
      ((∫ x, φ x • H x) = -(∫ x, f x • gradient φ x)) ↔
        ∀ v : Space d, -(∫ x, f x * fderiv ℝ φ x v) = ∫ x, φ x * inner ℝ (H x) v := by
    have h1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
    have hgc : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp
        (h1.continuous_fderiv (by norm_num))
    have hgs : HasCompactSupport (gradient φ) := by
      apply (hφ.2.fderiv ℝ).mono
      intro x hx
      change gradient φ x ≠ 0 at hx
      change fderiv ℝ φ x ≠ 0
      intro h
      exact hx (by rw [gradient,h,map_zero])
    have ht := hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    have hu := hl.integrable_smul_right_of_hasCompactSupport hgc hgs
    rw [ext_iff_inner_right ℝ]
    apply forall_congr'
    intro v
    rw [inner_neg_left,test_inner φ H ht,test_inner f (gradient φ) hu]
    simp only [R136.bv_gradient_inner, eq_comm]
  constructor
  · rintro ⟨hl,hi,h⟩
    exact ⟨hl,hi,fun φ hc hk => (tests hl hi φ ⟨hc,hk⟩).mp (h φ ⟨hc,hk⟩)⟩
  · rintro ⟨hl,hi,h⟩
    exact ⟨hl,hi,fun φ hc => (tests hl hi φ hc).mpr (h φ hc.1 hc.2)⟩

/-- The uncentered maximal output is finite almost everywhere, with the two real
representatives equal pointwise on every integrable input. -/
lemma output_eq [Nonempty (Fin d)] {f : Space d → ℝ} (hf : Integrable f volume)
    {α : ℝ} (hα : 0 < α) :
    (∀ᵐ x ∂volume, maximal α f x < ⊤) ∧ M α f = R136.actualMaxReal α (fun x => |f x|) := by
  constructor
  · filter_upwards [R136.posMax_nonnegative_ae_finite hα.le hf.abs (fun _ => abs_nonneg _)] with x hx
    rw [maximal_eq hf]
    exact lt_top_iff_ne_top.mpr hx
  · funext x
    rw [M,maximal_eq hf,R136.actualMaxReal]

/-- The Sobolev part of Theorem 1.1 for the frozen ball and gradient definitions. -/
theorem sobolev_endpoint (hd : 2 ≤ d) (a A : ℝ) (ha : 0 < a) (hA : a ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Icc a A,
      ∀ (f : Space d → ℝ) (H : Space d → Space d), Sobolev f H →
        ∃ K, MaxGradient α f K ∧ eLpNorm K 1 volume ≤ ENNReal.ofReal C * eLpNorm H 1 volume := by
  cases d with
  | zero => omega
  | succ n =>
    letI : Nonempty (Fin (n+1)) := ⟨0⟩
    obtain ⟨C,hC,h⟩ := R17.actual_ball_W11_endpoint n (by omega) a A ha hA
    refine ⟨C,hC,?_⟩
    intro α hα f H hf
    have hw := ((gradient_iff f H).mp hf.2).2
    obtain ⟨hl,K,hi,hk,hb⟩ := h α hα.1 hα.2 f hf.1 H hw.1 hw.2
    obtain ⟨hfin,he⟩ := output_eq hf.1 (ha.trans_le hα.1)
    refine ⟨K,⟨hfin,?_⟩,?_⟩
    · rw [he,gradient_iff]
      exact ⟨hl,hi,hb⟩
    · rw [l1_formula hi,l1_formula hw.1,← ENNReal.ofReal_mul hC.le]
      exact ENNReal.ofReal_le_ofReal hk

/-- The critical extended norm agrees with the finite-moment real power used in R17. -/
lemma qd_formula (hd : 2 ≤ d) {f : Space d → ℝ} (hm : AEStronglyMeasurable f volume)
    (hf : R17.qMoment (R136.bvSobolevExponent d) f < ⊤) :
    eLpNorm f (qd d) volume = ENNReal.ofReal (R17.actualLqNorm (R136.bvSobolevExponent d) f) := by
  have hp := R136.bvSobolevExponent_pos hd
  rw [qd, ← R136.bvSobolevExponent_eq hd,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [R17.actualLqNorm, ENNReal.toReal_rpow,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf.ne)] <;> rfl

/-- Vanishing L¹ norm in the extended reals implies vanishing integrals of lengths. -/
lemma vanishing_integral {E : Type} [NormedAddCommGroup E] {f : ℕ → Space d → E}
    (hi : ∀ j, Integrable (f j) volume)
    (hc : Tendsto (fun j => eLpNorm (f j) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖f j x‖) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal (ENNReal.zero_ne_top)).comp hc
  rw [ENNReal.toReal_zero] at ht
  apply ht.congr'
  filter_upwards with j
  change (eLpNorm (f j) 1 volume).toReal = _
  rw [eLpNorm_one_eq_lintegral_eNorm (hi j).1, integral_norm_eq_lintegral_eNorm (hi j).1]

/-- Theorem 1.2. Simultaneous continuity in the positive aperture and the W^{1,1} input,
in the critical Lᵖ norm of values and the L¹ norm of gradients. -/
theorem theorem_1_2 (hd : 2 ≤ d) (f : Space d → ℝ) (F : ℕ → Space d → ℝ)
    (H : Space d → Space d) (G : ℕ → Space d → Space d)
    (α : ℝ) (a : ℕ → ℝ) (hf : Sobolev f H) (hF : ∀ j, Sobolev (F j) (G j))
    (hc : Tendsto (fun j => eLpNorm (F j - f) 1 volume + eLpNorm (G j - H) 1 volume)
      atTop (𝓝 0))
    (hα : 0 < α) (ha : ∀ j, 0 < a j) (ha' : Tendsto a atTop (𝓝 α)) :
    ∃ (K : Space d → Space d) (L : ℕ → Space d → Space d),
      MaxGradient α f K ∧ (∀ j, MaxGradient (a j) (F j) (L j)) ∧
      Tendsto (fun j => eLpNorm (M (a j) (F j) - M α f) (qd d) volume +
        eLpNorm (L j - K) 1 volume) atTop (𝓝 0) := by
  cases d with
  | zero => omega
  | succ n =>
    letI : Nonempty (Fin (n+1)) := ⟨0⟩
    have hfc : Tendsto (fun j => eLpNorm (F j - f) 1 volume) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
        (fun _ => bot_le) (fun _ => le_add_right le_rfl)
    have hgc : Tendsto (fun j => eLpNorm (G j - H) 1 volume) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
        (fun _ => bot_le) (fun _ => le_add_left le_rfl)
    have hfi := vanishing_integral (f := fun j => F j - f) (fun j => (hF j).1.sub hf.1) hfc
    have hgi := vanishing_integral (f := fun j => G j - H)
      (fun j => (hF j).2.2.1.sub hf.2.2.1) hgc
    obtain ⟨hl,hlj,K,L,hK,hL,hfin,hconv⟩ := R17.original_theorem_1_2 n hd f H hf.1
      ((gradient_iff _ _).mp hf.2).2 α hα a ha ha' F G (fun j => (hF j).1)
      (fun j => ((gradient_iff _ _).mp (hF j).2).2)
      (by simpa only [Pi.sub_apply,Real.norm_eq_abs] using hfi) hgi
    obtain ⟨hx,he⟩ := output_eq hf.1 hα
    have hj (j : ℕ) := output_eq (hF j).1 (ha j)
    refine ⟨K,L,⟨hx,?_⟩,?_,?_⟩
    · rw [he,gradient_iff]
      exact ⟨hl,hK⟩
    · intro j
      refine ⟨(hj j).1,?_⟩
      rw [(hj j).2,gradient_iff]
      exact ⟨hlj j,hL j⟩
    · have ht := ENNReal.tendsto_ofReal hconv
      rw [ENNReal.ofReal_zero] at ht
      apply ht.congr'
      filter_upwards with j
      rw [(hj j).2,he,
        qd_formula hd ((hlj j).aestronglyMeasurable.sub hl.aestronglyMeasurable) (hfin j),
        l1_formula (show Integrable (L j - K) volume from (hL j).1.sub hK.1)]
      exact ENNReal.ofReal_add (by unfold R17.actualLqNorm; positivity)
        (integral_nonneg fun _ => norm_nonneg _)

/-- Convert a polar gradient into the vector measure of its density. -/
def polarMeasure {u : Space d → ℝ} (G : R136.PolarGradient univ u) : Derivative d :=
  G.mass.withDensityᵥ G.polar

/-- The unit polar field makes this conversion isometric on every measurable set. -/
lemma polar_variation {u : Space d → ℝ} (G : R136.PolarGradient univ u) :
    (polarMeasure G).variation = G.mass := by
  rw [polarMeasure, Measure.variation_withDensityᵥ (R136.polarGradient_integrable G)]
  have he : (fun x => ‖G.polar x‖ₑ) =ᵐ[G.mass] (1 : Space d → ℝ≥0∞) := by
    filter_upwards [G.polar_unit] with x hx
    rw [← ofReal_norm,hx]
    simp
  rw [withDensity_congr_ae he,withDensity_one]

/-- Integrating a simple scalar function against the polar measure amounts to
integrating its product with the unit polar field against the mass. -/
lemma polar_simple {u : Space d → ℝ} (G : R136.PolarGradient univ u)
    (s : SimpleFunc (Space d) ℝ) :
    (∫ᵛ x, s x ∂•(polarMeasure G)) = ∫ x, s x • G.polar x ∂G.mass := by
  letI : IsFiniteMeasure G.mass := ⟨G.finite⟩
  letI : IsFiniteMeasure (polarMeasure G).variation := by rw [polar_variation]; infer_instance
  have hi (a : SimpleFunc (Space d) ℝ) : Integrable (fun x => a x • G.polar x) G.mass := by
    apply (a.integrable_of_isFiniteMeasure (μ := G.mass)).norm.mono'
      (a.measurable.aestronglyMeasurable.smul G.polar_measurable.aestronglyMeasurable)
    filter_upwards [G.polar_unit] with x hx
    simp [norm_smul,hx]
  induction s using SimpleFunc.induction with
  | @const c A hs =>
    have he : (⇑(SimpleFunc.piecewise A hs (SimpleFunc.const (Space d) c)
        (SimpleFunc.const (Space d) (0:ℝ)))) = A.indicator (fun _ => c) := by
      funext x
      by_cases hx : x ∈ A <;> simp [SimpleFunc.piecewise_apply,hx]
    simp_rw [he]
    have hx : (fun x => A.indicator (fun _ => c) x • G.polar x) =
        A.indicator (fun x => c • G.polar x) := by
      funext x
      by_cases h : x ∈ A <;> simp [h]
    rw [VectorMeasure.integral_indicator_const c hs,hx,integral_indicator hs,integral_smul]
    change c • G.mass.withDensityᵥ G.polar A = _
    rw [withDensityᵥ_apply (R136.polarGradient_integrable G) hs]
  | @add a b _ ha hb =>
    change (∫ᵛ x, a x + b x ∂•(polarMeasure G)) = ∫ x, (a x + b x) • G.polar x ∂G.mass
    simp_rw [add_smul]
    rw [VectorMeasure.integral_fun_add a.integrable_of_isFiniteMeasure
      b.integrable_of_isFiniteMeasure,integral_add (hi a) (hi b),ha,hb]

/-- Passage from simple functions to a compactly supported continuous test using
the same integrable bound for both integrals. -/
lemma polar_integral {u : Space d → ℝ} (G : R136.PolarGradient univ u)
    {φ : Space d → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ᵛ x, φ x ∂•(polarMeasure G)) = ∫ x, φ x • G.polar x ∂G.mass := by
  letI : IsFiniteMeasure G.mass := ⟨G.finite⟩
  let s := SimpleFunc.approxOn φ hc.measurable univ 0 (mem_univ (0 : ℝ))
  let b := fun x => ‖φ x‖ + ‖φ x‖
  have ht (x : Space d) : Tendsto (fun n => s n x) atTop (𝓝 (φ x)) :=
    SimpleFunc.tendsto_approxOn hc.measurable (mem_univ (0 : ℝ)) (x := x) (by simp)
  have hb (n : ℕ) (x : Space d) : ‖s n x‖ ≤ b x :=
    SimpleFunc.norm_approxOn_zero_le hc.measurable (mem_univ (0 : ℝ)) x n
  have hi : Integrable φ G.mass := hc.integrable_of_hasCompactSupport hk
  have hbi : Integrable b G.mass := hi.norm.add hi.norm
  have hl : Tendsto (fun n => ∫ᵛ x, s n x ∂•(polarMeasure G)) atTop
      (𝓝 (∫ᵛ x, φ x ∂•(polarMeasure G))) := by
    apply VectorMeasure.tendsto_integral_of_dominated_convergence b
    · exact fun n => (s n).measurable.aestronglyMeasurable
    · rw [polar_variation]
      exact hbi
    · exact fun n => Eventually.of_forall (hb n)
    · exact Eventually.of_forall ht
  have hr : Tendsto (fun n => ∫ x, s n x • G.polar x ∂G.mass) atTop
      (𝓝 (∫ x, φ x • G.polar x ∂G.mass)) := by
    refine tendsto_integral_of_dominated_convergence b (fun n =>
      (s n).measurable.aestronglyMeasurable.smul G.polar_measurable.aestronglyMeasurable) hbi ?_ ?_
    · intro n
      filter_upwards [G.polar_unit] with x hx
      simpa only [norm_smul,hx,mul_one] using hb n x
    · exact Eventually.of_forall fun x => (ht x).smul tendsto_const_nhds
  simp_rw [polar_simple G] at hl
  exact tendsto_nhds_unique hl hr

/-- The pairing of a locally integrable scalar and the gradient of a test is integrable. -/
lemma test_integrable {u φ : Space d → ℝ} (hu : LocallyIntegrable u volume)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (fun x => u x • gradient φ x) volume := by
  have h1 : ContDiff ℝ 1 φ := hc.of_le (by norm_num)
  apply hu.integrable_smul_right_of_hasCompactSupport
    ((InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp
      (h1.continuous_fderiv (by norm_num)))
  apply (hk.fderiv ℝ).mono
  intro x hx
  change gradient φ x ≠ 0 at hx
  change fderiv ℝ φ x ≠ 0
  intro h
  exact hx (by rw [gradient,h,map_zero])

/-- Scalar integration by parts for the polar gradient yields the frozen vector identity. -/
lemma polar_derivative {u : Space d → ℝ} (hu : LocallyIntegrable u volume) (G : R136.PolarGradient univ u) :
    HasDerivative u (polarMeasure G) := by
  refine ⟨hu,by rw [polar_variation]; exact G.finite,?_⟩
  rintro φ ⟨hc,hk⟩
  rw [polar_integral G hc.continuous hk]
  apply ext_inner_right ℝ
  intro v
  rw [inner_neg_left,test_inner u (gradient φ) (test_integrable hu hc hk)]
  simp_rw [R136.bv_gradient_inner]
  rw [G.ibp φ hc hk (subset_univ _) v]
  let L : Space d →L[ℝ] ℝ := innerSL ℝ v
  rw [real_inner_comm]
  change L (∫ x, φ x • G.polar x ∂G.mass) = _
  rw [← L.integral_comp_comm (R136.polarGradient_mul_test_integrable G φ hc.continuous hk)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,smul_eq_mul]
  change φ x*inner ℝ v (G.polar x) = φ x*inner ℝ (G.polar x) v
  rw [real_inner_comm v]

/-- Reconstruct a polar derivative with controlled total mass directly from the
frozen distributional identity, by bounding each coordinate test. -/
lemma polar_of_derivative {u : Space d → ℝ} {D : Derivative d} (hD : HasDerivative u D) :
    ∃ G : R136.PolarGradient univ u,
      G.mass univ ≤ ENNReal.ofReal ((d : ℝ) * 3) * D.variation univ := by
  letI : IsFiniteMeasure D.variation := ⟨hD.2.1⟩
  have ht (i : Fin d) (φ : R136.BVTestSpace d) (B : ℝ) (hB : 0 ≤ B)
      (hb : ∀ x, |φ.val x| ≤ B) :
      ‖R136.BVTestAction u hD.1 (EuclideanSpace.single i 1) φ‖ ≤ D.variation.real univ * B := by
    let e : Space d := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
    have hh := congrArg (fun z => inner ℝ z e) (hD.2.2 φ.val ⟨φ.2.1,φ.2.2⟩)
    change inner ℝ (∫ᵛ x, φ.val x ∂•D) e = inner ℝ (-(∫x,u x • gradient φ.val x)) e at hh
    rw [inner_neg_left,test_inner u (gradient φ.val) (test_integrable hD.1 φ.2.1 φ.2.2)] at hh
    simp_rw [R136.bv_gradient_inner] at hh
    change ‖-(∫ x, u x * fderiv ℝ φ.val x e)‖ ≤ _
    rw [← hh]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [he,mul_one]
    have hφ : ∀ᵐ x ∂D.variation, ‖φ.val x‖ ≤ B :=
      Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x
    let L : ℝ →L[ℝ] Space d →L[ℝ] Space d := ContinuousLinearMap.lsmul ℝ ℝ
    refine (VectorMeasure.norm_integral_le_of_norm_le_const (μ := D) (B := L) hφ).trans ?_
    rw [mul_comm (D.variation.real univ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hB (show ‖L‖ ≤ 1 from ContinuousLinearMap.opNorm_lsmul_le))
      ENNReal.toReal_nonneg
  obtain ⟨G,hG⟩ := R136.actualGradient_of_sup_actions u hD.1
    (fun _ => D.variation.real univ) (fun _ => ENNReal.toReal_nonneg) ht
  refine ⟨G,hG.trans_eq ?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),measureReal_def,
    ENNReal.ofReal_toReal hD.2.1.ne,ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ENNReal.ofReal_natCast,mul_assoc]

/-- Theorem 1.1. The same constant on a compact aperture interval controls both the
weak gradient on W^{1,1} and total variation on BV. The output need only be locally integrable. -/
theorem theorem_1_1 (hd : 2 ≤ d) (a A : ℝ) (ha : 0 < a) (hA : a ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Icc a A,
      (∀ (f : Space d → ℝ) (H : Space d → Space d), Sobolev f H →
        ∃ K, MaxGradient α f K ∧ eLpNorm K 1 volume ≤ ENNReal.ofReal C * eLpNorm H 1 volume) ∧
      (∀ (f : Space d → ℝ) (D : Derivative d), BV f D →
        (∀ᵐ x ∂volume, maximal α f x < ⊤) ∧
        ∃ E, HasDerivative (M α f) E ∧ E.variation univ ≤ ENNReal.ofReal C * D.variation univ) := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨C,hC,hW⟩ := sobolev_endpoint hd a A ha hA
  obtain ⟨B,hB,hBV⟩ := R17.actual_aperture_BV d hd a A ha hA
  let K := B * ((d : ℝ) * 3)
  refine ⟨max C K,hC.trans_le (le_max_left _ _),?_⟩
  intro α hα
  constructor
  · intro f H hf
    obtain ⟨V,hV,hb⟩ := hW α hα f H hf
    exact ⟨V,hV,hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left C K)) _)⟩
  · intro f D hf
    obtain ⟨G,hG⟩ := polar_of_derivative hf.2
    obtain ⟨hl,T,ht⟩ := hBV α hα.1 hα.2 f hf.1 G
    obtain ⟨hfin,he⟩ := output_eq hf.1 (ha.trans_le hα.1)
    refine ⟨hfin,polarMeasure T,?_,?_⟩
    · rw [he]
      exact polar_derivative hl T
    · rw [polar_variation]
      apply ht.trans
      apply (mul_le_mul_right hG (ENNReal.ofReal B)).trans
      rw [← mul_assoc,← ENNReal.ofReal_mul hB.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right C K)) _

/-- Uniqueness of the input derivative identifies its variation as a measure, so
the polar reconstruction preserves the mass on every cube and every null set. -/
lemma polar_exact {g : Space d → ℝ} {D : Derivative d} (hg : HasDerivative g D) :
    ∃ G : R136.PolarGradient univ g, D.variation = G.mass := by
  obtain ⟨G,_⟩ := polar_of_derivative hg
  have h := polar_derivative hg.1 G
  have he : D = polarMeasure G := vector_ext_test hg.2.1 h.2.1 fun φ hc hk =>
    (hg.2.2 φ ⟨hc,hk⟩).trans (h.2.2 φ ⟨hc,hk⟩).symm
  exact ⟨G,by rw [he,polar_variation]⟩

/-- Even when the interval reaches arbitrarily small scales, one and the same
maximal function bounds all the signed samples at almost every point. -/
lemma signed_band_ae [Nonempty (Fin d)] {F : Set (Pair d)} [Nonempty ↥F]
    {B ρ δ : ℝ} (hρ : 0 < ρ) (T : ↥F → R17.GeneralPair d B ρ δ)
    (hT : ∀ P : ↥F, (T P).L.body = P.val.1 ∧ ∀ (g : Space d → ℝ) (x b : Space d) (r : ℝ),
      R17.pairValue (T P) g x (r,b) = sample g P.val x b r)
    {g : Space d → ℝ} (hg : Integrable g volume) {J : Set ℝ} (hn : J.Nonempty)
    (hp : J ⊆ Ioi 0) :
    ∀ᵐ x ∂volume, signedSup F J g x = (R17.generalBand T g J x : EReal) := by
  letI : Nonempty (R17.GeneralParameter T J) := R17.generalParameter_nonempty T hρ.le hn
  filter_upwards [R136.posMax_nonnegative_ae_finite (α := 1) zero_le_one hg.abs
    (fun y => abs_nonneg (g y))] with x hx
  let v := R17.generalParameterValue T g x (J := J)
  have hb : BddAbove (range v) := by
    refine ⟨R17.generalKernelBallRatio d B * R17.maxReal 1 (fun y => |g y|) x,?_⟩
    rintro _ ⟨p,rfl⟩
    exact (le_abs_self _).trans
      (R17.generalParameterValue_abs_le_max T hg (fun _ hr => hp hr) x p hx)
  have hlu (p : R17.GeneralParameter T J) : (v p : EReal) ≤ signedSup F J g x := by
    change (R17.pairValue (T p.i) g x (p.r,p.b) : EReal) ≤ _
    rw [(hT p.i).2]
    have hk : p.b ∈ p.i.val.1 := by rw [← (hT p.i).1]; exact p.hb
    unfold signedSup
    exact le_iSup_of_le p.r (le_iSup_of_le p.hr (le_iSup_of_le p.i.val
      (le_iSup_of_le p.i.property (le_iSup_of_le p.b (le_iSup_of_le hk le_rfl)))))
  have hle : signedSup F J g x ≤ (R17.generalBand T g J x : EReal) := by
    refine iSup_le fun r => iSup_le fun hr => iSup_le fun P => iSup_le fun hP =>
      iSup_le fun b => iSup_le fun h => EReal.coe_le_coe_iff.mpr ?_
    let i : ↥F := ⟨P,hP⟩
    let p : R17.GeneralParameter T J := ⟨i,r,hr,b,by rw [(hT i).1]; exact h⟩
    change sample g i.val x b r ≤ _
    rw [← (hT i).2]
    exact le_csSup hb (mem_range_self (f := v) p)
  have ht := (hle.trans_lt (EReal.coe_lt_top _)).ne
  have hl := ((EReal.bot_lt_coe _).trans_le (hlu (Classical.choice inferInstance))).ne'
  apply le_antisymm hle
  refine le_trans ?_ (EReal.coe_toReal_le hl)
  apply EReal.coe_le_coe_iff.mpr
  apply csSup_le (range_nonempty v)
  rintro _ ⟨p,rfl⟩
  exact EReal.coe_le_coe_iff.mp ((hlu p).trans (EReal.le_coe_toReal ht))

/-- The extended critical norm is a power of the moment even without a prior
finiteness assertion for the moment. -/
lemma critical_moment (hd : 2 ≤ d) {f : Space d → ℝ} (hm : AEStronglyMeasurable f volume) :
    eLpNorm f (qd d) volume = R17.qMoment (R136.bvSobolevExponent d) f ^
      (1 / R136.bvSobolevExponent d) := by
  have hp := R136.bvSobolevExponent_pos hd
  rw [qd, ← R136.bvSobolevExponent_eq hd,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rfl

/-- Theorem 2.1. Global critical norm, variation, singular measure and local cube
estimates, uniform over the family, positive radius interval and BV datum. -/
theorem theorem_2_1 (hd : 2 ≤ d) (B ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Set (Pair d)) (I : Set ℝ) (g : Space d → ℝ) (D : Derivative d),
      Family B ρ δ F → I.Nonempty → Convex ℝ I → I ⊆ Ioi 0 → BV g D →
      (∀ᵐ x ∂volume, ⊥ < signedSup F I g x ∧ signedSup F I g x < ⊤) ∧
      eLpNorm (S F I g) (qd d) volume ≤ ENNReal.ofReal C * eLpNorm g (qd d) volume ∧
      ∃ E, HasDerivative (S F I g) E ∧ E.variation univ ≤ ENNReal.ofReal C * D.variation univ ∧
        SingularBound C E D ∧ ∀ (z : Space d) (s : ℝ), 0 < s → (∀ r ∈ I, r ≤ s / 4) →
          E.variation (cube z s) ≤ ENNReal.ofReal C * D.variation (cube z (3 * s)) := by
  cases d with
  | zero => omega
  | succ n =>
    letI : Nonempty (Fin (n+1)) := ⟨0⟩
    obtain ⟨C,hC,H⟩ := R17.actual_general_full_BV n hd (le_max_right B 0) hρ hδ
    let q := R136.bvSobolevExponent (n+1)
    have hq : 0 < q := R136.bvSobolevExponent_pos hd
    let A := ENNReal.ofReal (R17.generalKernelBallRatio (n+1) (max B 0)) ^ q *
      ENNReal.ofReal ((2 * ((1 + (1:ℝ))^(n+1)) * (3:ℝ)^(n+1)) *
        q * (2:ℝ)^(q-1) / (q-1))
    let W := A ^ (1 / q)
    have hw : 0 ≤ 1 / q := by positivity
    have hW : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hw
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
    let M₀ := max C W.toReal
    have hC' : ENNReal.ofReal C ≤ ENNReal.ofReal M₀ :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hW' : W ≤ ENNReal.ofReal M₀ :=
      (ENNReal.ofReal_toReal hW).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    refine ⟨M₀,hC.trans_le (le_max_left _ _),?_⟩
    intro F I g D hF hn hc hp hg
    letI : Nonempty ↥F := hF.1.to_subtype
    choose T hT using fun P : ↥F => pair_model hρ (hF.2 P.val P.property)
    obtain ⟨G,hG⟩ := polar_exact hg.2
    obtain ⟨hL,K,hK,hS,hQ,hV⟩ := H T g hg.1 G hn hp hc.ordConnected
    have he := signed_band_ae hρ T hT hg.1 hn hp
    have he' : S F I g =ᵐ[volume] R17.generalBand T g I := by
      filter_upwards [he] with x hx
      rw [S,hx,EReal.toReal_coe]
    refine ⟨?_,?_,polarMeasure K,?_,?_,?_,?_⟩
    · filter_upwards [he] with x hx
      rw [hx]
      exact ⟨EReal.bot_lt_coe _,EReal.coe_lt_top _⟩
    · rw [eLpNorm_congr_ae he',critical_moment hd hL.aestronglyMeasurable,
        critical_moment hd hg.1.aestronglyMeasurable]
      change R17.qMoment q (R17.generalBand T g I) ≤ A * R17.qMoment q g at hV
      apply (ENNReal.rpow_le_rpow hV hw).trans
      rw [ENNReal.mul_rpow_of_nonneg _ _ hw]
      exact mul_le_mul_left hW' _
    · exact polar_derivative (hL.congr he'.symm) (R136.polarGradient_ae_congr K he'.symm)
    · rw [polar_variation,hG]
      exact hK.trans (mul_le_mul_left hC' _)
    · intro Z hZ hz
      letI : IsFiniteMeasure K.mass := ⟨K.finite⟩
      letI : IsFiniteMeasure G.mass := ⟨G.finite⟩
      have hs := Measure.le_iff.mp hS Z hZ
      rw [Measure.smul_apply,smul_eq_mul,R17.measure_singular_apply_null K.mass hZ hz,
        R17.measure_singular_apply_null G.mass hZ hz] at hs
      rw [polar_variation,hG]
      exact hs.trans (mul_le_mul_left hC' _)
    · intro z s hs hr
      have hI : I ⊆ Ioc 0 (s/4) := fun r h => ⟨hp h,hr r h⟩
      have h := hQ (s/4) (by positivity) hI z (s/2) (by positivity) (by linarith)
      rw [show 3 * (s/2) = (3*s)/2 by ring] at h
      rw [polar_variation,hG]
      exact h.trans (mul_le_mul_left hC' _)

/-- Lemma 3.1. The one-sided derivative estimate on one cube, with the factor B
outside the constant and an arbitrary nonempty compact set of radii in [s,2s]. -/
theorem lemma_3_1 (hd : 2 ≤ d) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B s : ℝ) (F : Set (Pair d)) (J : Set ℝ) (g : Space d → ℝ)
      (z n : Space d) (u : Fin (d - 1) → Space d) (L : Space d → List (ℝ × Signed d)),
      Family B ρ δ F → F.Finite → 0 < s → J.Nonempty → IsCompact J → J ⊆ Icc s (2 * s) →
      Test g → Frame n u →
      (∀ v ∈ directions n u, Decomposes g v (cube z (21 * s)) s (L v)) →
      let G := S F J g
      (∫ x in cube z s ∩ {x | inner ℝ n (gradient G x) ≤ eta d * ‖gradient G x‖},
        ‖gradient G x‖) ≤ C * B * errorSum (directions n u) L := by
  cases d with
  | zero => omega
  | succ m =>
    letI : Nonempty (Fin (m+1)) := ⟨0⟩
    obtain ⟨Z,hZ⟩ := cube_cover (m+1)
    obtain ⟨C,hC,H⟩ := single_ball hd hρ hδ
    refine ⟨(Z.card:ℝ)*C + 1,by positivity,?_⟩
    intro B s F J g z n u L hF hf hs hj hJ hJsub hg hn hl
    have hB : 0 ≤ B := by
      obtain ⟨P,hP⟩ := hF.1
      obtain ⟨x,hx⟩ := (hF.2 P hP).2.2.2.exists
      exact hx.1.trans hx.2.1
    letI : Fintype ↥F := hf.fintype
    letI : Nonempty ↥F := hF.1.to_subtype
    choose T hT using fun P : ↥F => pair_model hρ (hF.2 P.val P.property)
    have he : S F J g = R17.generalFiniteBand T g J :=
      funext (attained_band hρ T hT hg.1.continuous hJ hj)
    have hη : eta (m+1) = R17.generalEta (m+1) := by
      unfold eta allowance R17.generalEta
      rw [div_div]
      congr 1
      ring
    obtain ⟨K,hK⟩ := R17.smooth_compact_lipschitz
      (show ContDiff ℝ 1 g from hg.1.of_le (by norm_num)) hg.2
    have hL := R17.generalFiniteBand_lipschitz T hρ.le hK hJ hj
    have hS := R17.generalFiniteBand_compactSupport T hρ.le hg.1.continuous hg.2 hJ hj
      (Rmax := 2*s) (by positivity) (fun _ ht => ⟨hs.trans_le (hJsub ht).1,(hJsub ht).2⟩)
    have hi := R136.bv_gradient_compact_integrable hL hS
    dsimp only
    rw [he,hη]
    have hC' (p) (hp : p ∈ Z) := H (le_max_right B 0) T s hs J hJ hj hJsub g hg
      (z + s • p) z n u L hn hl ((hZ z s hs).2 p hp)
    apply (cone_cover hi (hZ z s hs).1).trans
    apply (Finset.sum_le_sum hC').trans
    rw [Finset.sum_const,nsmul_eq_mul,max_eq_left hB]
    have hD := errorSum_nonneg (directions n u) L
    nlinarith only [mul_nonneg hB hD]

open MeasureGrid

/-- Lemma 4.1. There are spatially Lipschitz transitions with bounded cost and both
weighted sums controlled by the total variation of the given vector measure. -/
theorem lemma_4_1 (hd : 2 ≤ d) :
    let A := (fixedNet d).val
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (μ : Derivative d) (θ : ℕ → Grid d → Space d)
      (n₀ : Space d),
      1 ≤ N → μ.variation univ < ⊤ → (∃ K, IsCompact K ∧ μ.variation Kᶜ = 0) →
      (∀ k ∈ Finset.Icc 1 N, ∀ q, ‖θ k q‖ = 1 ∧ moment μ k q = mass μ k q • θ k q) →
      n₀ ∈ A →
      ∃ (P : Transitions d) (ζ : Marginals d), Chain N A n₀ P ζ ∧
        (∀ k ∈ Finset.Icc 1 N, ∀ᵐ x ∂volume, cost A P ζ k x ≤ C) ∧
        badSum N A μ θ ζ ≤ ENNReal.ofReal C * μ.variation univ ∧
        costSum N A μ P ζ ≤ ENNReal.ofReal C * μ.variation univ := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  intro A
  have hA : Net A := (fixedNet d).property
  let S : Finset ↥A := Finset.univ
  let D := S.card
  let τ : ℝ := 1/40
  have hnet (v : Space d) (hv : ‖v‖ = 1) :
      ∃ i ∈ S, ‖i.val - v‖ ≤ τ/16 := by
    obtain ⟨i,hi,hh⟩ := hA.2 v hv
    exact ⟨⟨i,hi⟩,Finset.mem_univ _,by rw [norm_sub_rev]; exact hh⟩
  have hτ : 0 < τ := by norm_num [τ]
  let L : ℝ := 1 + 4 * (2:ℝ)^d * d
  let U : ℝ := D / (τ/16)^2 * R17.angularGridConstant d
  let V := R17.historyGridConstant d τ
  let C := max L (max U V)
  have hL : L ≤ C := le_max_left _ _
  have hU : U ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hV : V ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,(show 0 < L by unfold L; positivity).trans_le hL,?_⟩
  intro N μ θ n₀ hN hμ hk hθ hn
  obtain _|N := N
  · omega
  obtain ⟨K,hK,hzero⟩ := hk
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mp hK.isBounded
  let s₀ := scale (N+1)
  have hs₀ : 0 < s₀ := scale_pos _
  obtain ⟨B,hB⟩ := exists_nat_gt (r / s₀)
  have hbox : ∀ᵐ y ∂μ.variation, ∀ i, |y i| ≤ s₀*(B:ℝ) := by
    have hm : ∀ᵐ y ∂μ.variation, y ∈ K := hzero
    filter_upwards [hm] with y hy
    intro i
    have hp : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    have hy' : ‖y‖ ≤ r := by simpa using hr hy
    exact hp.trans (hy'.trans (((div_lt_iff₀ hs₀).mp hB).le.trans_eq (mul_comm _ _)))
  obtain ⟨M,hM⟩ := exists_nat_gt ((B:ℝ) + 30*(2:ℝ)^N)
  let z₀ : R17.LatticeIndex d M := ⟨fun _ => 0,R17.gridBox_mem.mpr (by intro i; simp)⟩
  let s := R17.forwardScale s₀ N
  let a := levelWeight (M := M) s₀ N μ
  let b := levelDirection (M := M) n₀ s₀ N μ
  let Θ := fun k => R17.preferredDirection (a k) (b k)
  have hunit (k) (z : R17.LatticeIndex d M) : ‖Θ k z‖ = 1 :=
    unitDir_unit n₀ (hA.1 n₀ hn) _ _ _
  choose ν hν using fun k z => hnet (Θ k z) (hunit k z)
  let i₀ : ↥A := ⟨n₀,hn⟩
  let u := R17.pointMass i₀
  have hu : ∀ i, 0 ≤ u i := R17.pointMass_nonneg _
  have hum : ∑ i, u i = 1 := R17.pointMass_sum _
  let R := fun k => R17.gridMixedRow (s k) τ z₀ Subtype.val (Θ k) (ν k) k
  have hp (k x) : R17.RowStochastic (R k x) := R17.gridMixedRow_stochastic hτ _ _ _ _ _ _
  have hs : ∀ k, 0 < s k := R17.forwardScale_pos hs₀ N
  have hl (k i j) : ∃ K : ℝ≥0, LipschitzWith K (fun x => R k x i j) :=
    R17.gridMixedRow_lipschitz (hs k) _ _ _ _ _ _ _ _
  obtain ⟨hc,hb⟩ := measure_weights hμ n₀ (hA.1 n₀ hn) hs₀ N B hbox hM hτ (by norm_num [τ]) z₀
    Subtype.val u hu hum ν S (fun k z => (hν k z).1) (fun k z => (hν k z).2)
  refine ⟨transition R,law R u,chain_of_rows R i₀ hp hl _,?_,?_,?_⟩
  · intro k hk
    obtain _|k := k
    · simp at hk
    have hk' : k ≤ N := Nat.le_of_succ_le_succ (Finset.mem_Icc.mp hk).2
    filter_upwards [R17.gridGoodPoint_ae s hs z₀ N] with x hx
    refine (cost_le s (level_scale N) hτ z₀ Θ ν u hu hum k x).trans (le_trans ?_ hL)
    let P := fun j => R j x
    have hprob : ∀ j, R17.RowStochastic (P j) := fun j => hp j x
    have hnn := R17.marginals_nonneg P u hu hprob k
    have htot := (R17.marginals_mass P u hprob k).trans hum
    have hrow (i : ↥A) : R17.gridMixedCost (s k) τ z₀ Subtype.val (Θ k) (ν k) k x i ≤ L :=
      global_row (hs k) hτ _ _ _ _ _ (hx k hk') i
    exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hnn i))).trans_eq
      (by rw [← Finset.sum_mul,htot,one_mul])
  · have hs' : (S.card:ℝ)/(τ/16)^2 * R17.angularGridConstant d ≤ C :=
      hU
    exact (bad_budget hμ hbox hM n₀ θ (fun k hk q => (hθ k hk q).2)
      hτ z₀ Θ ν u hu hum hb).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs') _)
  · exact (cost_budget hμ hbox hM hτ z₀ Θ ν u hu hum hc).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hV) _)

open LocalCharge

/-- Lemma 5.2. On each grid cell the mollified gradient and the normalized finer
oscillation are controlled by the cancellation charge and neighboring hat masses. -/
lemma local_oscillation_of_cancellation (hd : 2 ≤ d) (B ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (ψ : Space d → ℝ) (hψ : Mollifier ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Set (Pair d)) (g : Space d → ℝ) (r₀ : ℝ) (N : ℕ)
      (V A : Finset (Space d)) (u : Space d → Fin (d - 1) → Space d) (R β : Pieces d),
      Family B ρ δ F → F.Finite → Test g → r₀ ∈ Ioc 0 1 → LastLevel r₀ N →
      DirectionSetWithNet V A u → Cancellation g V N R β →
      ∀ k ∈ Finset.Icc 1 N, ∀ p : Grid d,
        (∫ x in cell k p, ‖gradient (smooth ψ g k) x‖ + (scale k)⁻¹ *
          oscillation F r₀ N k ψ g x) ≤ C * (charge V N k p β + localMass g k p) := by
  have hd' : 1 ≤ d := by omega
  letI : Nonempty (Fin d) := ⟨⟨0,hd'⟩⟩
  obtain ⟨b,hb,κ,hκ⟩ := reflect_density hψ
  obtain ⟨K,hK⟩ := R17.smooth_compact_lipschitz
    (show ContDiff ℝ 1 ψ from hψ.1.1.of_le (by norm_num)) hψ.1.2
  obtain ⟨L,hL,hpot⟩ := dual_potential hd'
  obtain ⟨Z,hZ⟩ := cell_cover d
  let T := max (R17.generalKernelBallRatio d (max B 0)) (R17.generalKernelBallRatio d b)
  let C₁ := (d:ℝ) * max b (max (K:ℝ) (2*b) * Real.sqrt (2*Real.sqrt d))
  let C₂ := (diameterFactor d T).toReal * (4*L)
  let C := C₁*4^d * (volume (closedBall (0:Space d) 1)).toReal + C₂
  have h₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have h₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨(Z.card:ℝ)*C+1,by positivity,?_⟩
  intro F g r₀ N V A u R β hF hf hg hr hn hv h k hk p
  letI : Fintype ↥F := hf.fintype
  letI : Nonempty ↥F := hF.1.to_subtype
  choose P hP using fun a : ↥F => pair_model hρ (hF.2 a.val a.property)
  have hg' : ContDiff ℝ 1 g := hg.1.of_le (by norm_num)
  obtain ⟨Kg,hKg⟩ := R17.smooth_compact_lipschitz hg' hg.2
  have hi := R136.bv_gradient_compact_integrable hKg hg.2
  have hr' (l : ℕ) (hl : l ∈ Icc k N) : (radii r₀ l).Nonempty :=
    (band_cover hr hn).1 l ⟨(Finset.mem_Icc.mp hk).1.trans hl.1,hl.2⟩
  let D := charge V N k p β + localMass g k p
  have hD : 0 ≤ D := budget_nonneg _ _ _ _ _ _
  let s := scale k
  have hs : 0 < s := scale_pos k
  let t := 4*s
  have ht : 0 < t := by unfold t; positivity
  let f := fun x => ‖gradient (smooth ψ g k) x‖
  let v := fun x => s⁻¹ * oscillation F r₀ N k ψ g x
  have hf' (x) : 0 ≤ f x := norm_nonneg _
  have hv' (x) : 0 ≤ v x := mul_nonneg (inv_nonneg.mpr hs.le) Metric.diam_nonneg
  have hball (c : Space d) (hc : c ∈ R17.closedCube (node k p) s) :
      (∫⁻ x in closedBall c t, ENNReal.ofReal (f x + v x)) ≤ ENNReal.ofReal (C*D) := by
    have hnorm := hpot (R17.normalizedInput c t g) (R17.normalizedInput_contDiff hg' c t)
      (R17.normalizedInput_compact hg.2 c ht) (t*(t^d)⁻¹ * D) (by positivity)
      (normalized_test hg' hi hv h hk p hc)
    have ho := ball_oscillation hd' P hρ.le (le_max_right B 0) κ hκ hg' hg.2
      (fun _ hj hj' => attained_band hρ P hP hg.1.continuous hj hj') hr' c hL hD hnorm
    exact ball_sum c hs hD h₂ h₁ hf' hv'
      (fun _ hx => gradient_bound κ hκ hK hg' hg.2 hi hv h hk p hc hx) ho
  obtain ⟨hcent,hcov⟩ := hZ k p
  apply (integrate_cover (Z := Z) hcov (fun x => add_nonneg (hf' x) (hv' x))
    (mul_nonneg hC hD) (fun z => hball _ (hcent z.val z.property))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD

namespace ScalarRecursion

variable [Nonempty (Fin d)]
set_option maxHeartbeats 3600000

lemma variation_scale (μ : Signed d) {a : ℝ} (ha : 0 ≤ a) (E : Set (Space d)) :
    (a • μ).variation E = ENNReal.ofReal a * μ.variation E := by
  rw [VectorMeasure.variation_smul,Measure.coe_nnreal_smul_apply,
    ← eNorm_eq_nnNorm,← ofReal_norm,Real.norm_of_nonneg ha]

lemma split_fraction {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hle : t ≤ a) :
    0 ≤ t / a ∧ t / a ≤ 1 ∧ (t / a) * a = t := by
  rcases ha.eq_or_lt with h|h
  · subst a
    have ht' := le_antisymm hle ht
    simp [ht']
  exact ⟨div_nonneg ht ha,(div_le_one h).mpr hle,div_mul_cancel₀ _ h.ne'⟩

lemma fraction_budget {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (x : ℝ≥0∞) :
    ENNReal.ofReal a * x + ENNReal.ofReal (1-a) * x = x := by
  rw [← add_mul,← ENNReal.ofReal_add ha (sub_nonneg.mpr hb),show a + (1-a) = 1 by ring,
    ENNReal.ofReal_one,one_mul]

/-- The two fractions remove equal mass, exhaust a Jordan part, and split
the variation on every measurable region, including off the support. -/
lemma jordan_step (ν : Signed d) :
    cancelledPart ν univ = 0 ∧ OneSign (ν - cancelledPart ν) ∧
      ∀ E, (cancelledPart ν).variation E + (ν - cancelledPart ν).variation E ≤
        ν.variation E := by
  let J := SignedMeasure.toJordanDecomposition ν
  let P := J.posPart
  let Q := J.negPart
  let a := P.real univ
  let b := Q.real univ
  let t := min a b
  let r := t / a
  let s := t / b
  have ha : 0 ≤ a := measureReal_nonneg
  have hb : 0 ≤ b := measureReal_nonneg
  have ht : 0 ≤ t := le_min ha hb
  obtain ⟨hr,hr',hra⟩ := split_fraction ha ht (min_le_left a b)
  obtain ⟨hs,hs',hsb⟩ := split_fraction hb ht (min_le_right a b)
  have eq : ν = P.toSignedMeasure - Q.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition ν).symm
  have rem : ν - cancelledPart ν =
      (1-r) • P.toSignedMeasure - (1-s) • Q.toSignedMeasure := by
    change ν - (r • P.toSignedMeasure - s • Q.toSignedMeasure) = _
    have hP : (1-r) • P.toSignedMeasure = P.toSignedMeasure-r • P.toSignedMeasure := by
      simpa only [one_smul] using (sub_smul (1:ℝ) r P.toSignedMeasure)
    have hQ : (1-s) • Q.toSignedMeasure = Q.toSignedMeasure-s • Q.toSignedMeasure := by
      simpa only [one_smul] using (sub_smul (1:ℝ) s Q.toSignedMeasure)
    rw [eq,hP,hQ]
    abel
  have ex (μ : Measure (Space d)) [IsFiniteMeasure μ] (h : t = μ.real univ)
      (E : Set (Space d)) : (1 - t / μ.real univ) * μ.real E = 0 := by
    by_cases hz : μ.real univ = 0
    · have he := le_antisymm ((measureReal_mono (μ := μ) (subset_univ E)).trans_eq hz)
        measureReal_nonneg
      rw [he,mul_zero]
    rw [h,div_self hz,sub_self,zero_mul]
  refine ⟨?_,⟨signed_finite _,?_⟩,?_⟩
  · change (r • P.toSignedMeasure - s • Q.toSignedMeasure) univ = 0
    simp only [FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
    exact sub_eq_zero.mpr (hra.trans hsb.symm)
  · rw [rem]
    rcases le_total a b with hab|hba
    · right
      intro E hE
      simp only [FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
        Measure.toSignedMeasure_apply_measurable hE]
      exact sub_nonpos.mpr ((ex P (min_eq_left hab) E).le.trans
        (mul_nonneg (sub_nonneg.mpr hs') measureReal_nonneg))
    · left
      intro E hE
      simp only [FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
        Measure.toSignedMeasure_apply_measurable hE]
      exact sub_nonneg.mpr ((ex Q (min_eq_right hba) E).le.trans
        (mul_nonneg (sub_nonneg.mpr hr') measureReal_nonneg))
  · intro E
    rw [rem]
    change (r • P.toSignedMeasure - s • Q.toSignedMeasure).variation E + _ ≤ _
    refine (add_le_add (VectorMeasure.variation_sub_le E)
      (VectorMeasure.variation_sub_le E)).trans_eq ?_
    rw [Measure.add_apply,Measure.add_apply,variation_scale _ hr,variation_scale _ hs,
      variation_scale _ (sub_nonneg.mpr hr'),variation_scale _ (sub_nonneg.mpr hs'),
      Measure.variation_toSignedMeasure,Measure.variation_toSignedMeasure,
      add_add_add_comm,fraction_budget hr hr',fraction_budget hs hs',
      ← SignedMeasure.totalVariation_eq_variation] <;> rfl

def children (q : Grid d) : Finset (Grid d) := Finset.univ.image (R17.fineChild q)

lemma step_scale (k : ℕ) : scale (k+1) = scale k / 2 := by
  rw [scale,scale,pow_succ,mul_inv_rev,div_eq_mul_inv,mul_comm]

lemma child_eq (k : ℕ) (q z : Grid d) :
    hat k q (node (k+1) z) = R17.interpolationCoeff (scale k) q z := by
  rw [hat_eq,node,step_scale] <;> rfl

lemma child_zero (k : ℕ) (q z : Grid d) (hz : z ∉ children q) :
    hat k q (node (k+1) z) = 0 := by
  rw [child_eq]
  exact R17.interpolationCoeff_of_not_child (scale_pos k)
    (fun j hj => hz (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩))

lemma child_support (k : ℕ) (q z : Grid d) (hz : z ∈ children q) :
    tsupport (hat (k+1) z) ⊆ tsupport (hat k q) := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  rw [hat_eq,hat_eq,step_scale]
  exact closure_mono (R17.fineHat_support_subset (scale_pos k) q j)

lemma refine_hat (k : ℕ) (q : Grid d) (x : Space d) :
    hat k q x = ∑ z ∈ children q, hat k q (node (k+1) z) * hat (k+1) z x := by
  simp_rw [child_eq,hat_eq,step_scale]
  rw [R17.tensorHat_refine (scale_pos k).ne',children,
    Finset.sum_image (fun a _ b _ h => R17.fineChild_injective q h)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [R17.interpolationCoeff_fineChild (scale_pos k).ne']

lemma hat_nn (k : ℕ) (q : Grid d) (x : Space d) : 0 ≤ hat k q x := by
  rw [hat_eq]
  exact R17.tensorHat_nonneg _ _ _

lemma hat_int {f : Space d → ℝ} (hf : Integrable f volume) (k : ℕ) (q : Grid d) :
    Integrable (fun x => hat k q x * f x) volume := by
  rw [hat_eq]
  exact hf.bdd_mul (R17.tensorHat_lipschitz (scale_pos k) q).continuous.aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (R17.tensorHat_nonneg _ _ _)]
      exact Finset.prod_le_one₀ (fun _ _ => R17.hat_nonneg _) (fun _ _ => R17.hat_le_one _))

lemma refine_int {f : Space d → ℝ} (hf : Integrable f volume) (k : ℕ) (q : Grid d)
    (E : Set (Space d)) :
    (∫ x in E, hat k q x * f x) = ∑ z ∈ children q, hat k q (node (k+1) z) *
      ∫ x in E, hat (k+1) z x * f x := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun z _ => ((hat_int hf (k+1) z).const_mul (hat k q (node (k+1) z))).integrableOn)]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [← mul_assoc,← Finset.sum_mul,← refine_hat]

/-- Each row has finite support, even when the number of intervening levels
is large. -/
def row (k l : ℕ) (q : Grid d) (b : Grid d → ℝ) : ℝ :=
  ∑' z, hat k q (node l z) * b z

lemma row_diag (k : ℕ) (q : Grid d) (b : Grid d → ℝ) : row k k q b = b q := by
  have hv (z : Grid d) : hat k q (node k z) = if z = q then 1 else 0 := by
    rw [hat_eq]
    exact R17.tensorHat_grid_exact (scale_pos k).ne' q z
  simp [row,hv,ite_mul]

lemma row_step (k l : ℕ) (q : Grid d) (b : Grid d → ℝ) :
    row k l q b = ∑ z ∈ children q, hat k q (node (k+1) z) * row (k+1) l z b := by
  have hi (z : Grid d) : Summable (fun y => hat (k+1) z (node l y) * b y) := by
    obtain ⟨M,hM⟩ := node_window (k+1) l z
    exact summable_of_ne_finset_zero (s := R17.gridBox d M)
      (fun y hy => by rw [hM y hy,zero_mul])
  let w := fun z : Grid d => hat k q (node (k+1) z)
  let t := fun (z y : Grid d) => w z * (hat (k+1) z (node l y) * b y)
  have ht (z) (_ : z ∈ children q) : Summable (t z) := (hi z).mul_left (w z)
  calc
    row k l q b = ∑' y, ∑ z ∈ children q, t z y := by
      apply tsum_congr
      intro y
      rw [refine_hat k q (node l y),Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ z ∈ children q, ∑' y, t z y := Summable.tsum_finsetSum ht
    _ = _ := Finset.sum_congr rfl fun z _ => (hi z).tsum_mul_left (w z)

/-- The first argument after f counts how many finer levels remain. -/
def levels (f : Space d → ℝ) : ℕ → ℕ → Grid d → Signed d
  | 0, k, q => volume.withDensityᵥ (fun x => hat k q x * f x)
  | m+1, k, q => ∑ z ∈ children q, hat k q (node (k+1) z) •
      (levels f m (k+1) z - cancelledPart (levels f m (k+1) z))

def incoming (f : Space d → ℝ) (N k : ℕ) (q : Grid d) : Signed d := levels f (N-k) k q

def removed (f : Space d → ℝ) (N k : ℕ) (q : Grid d) : Signed d :=
  cancelledPart (incoming f N k q)

def rest (f : Space d → ℝ) (N k : ℕ) (q : Grid d) : Signed d :=
  incoming f N k q - removed f N k q

lemma finest (f : Space d → ℝ) (N : ℕ) (q : Grid d) :
    incoming f N N q = volume.withDensityᵥ (fun x => hat N q x * f x) := by
  rw [incoming,Nat.sub_self,levels]

lemma coarser (f : Space d → ℝ) {k N : ℕ} (h : k < N) (q : Grid d) :
    incoming f N k q = ∑ z ∈ children q, hat k q (node (k+1) z) • rest f N (k+1) z := by
  rw [incoming,show N-k = (N-(k+1))+1 by omega,levels] <;> rfl

lemma coarser_apply (f : Space d → ℝ) {k N : ℕ} (h : k < N) (q : Grid d)
    (E : Set (Space d)) :
    incoming f N k q E = ∑ z ∈ children q, hat k q (node (k+1) z) * rest f N (k+1) z E := by
  rw [coarser f h]
  simp only [FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]

lemma recursion {f : Space d → ℝ} (hf : Integrable f volume) {k N : ℕ} (h : k ≤ N)
    (q : Grid d) (E : Set (Space d)) (hE : MeasurableSet E) :
    incoming f N k q E =
      if k = N then ∫ x in E, hat k q x * f x
      else ∑' z : Grid d, hat k q (node (k+1) z) * rest f N (k+1) z E := by
  split_ifs with he
  · subst k
    rw [finest,withDensityᵥ_apply (hat_int hf _ _) hE]
  rw [coarser_apply f (lt_of_le_of_ne h he)]
  exact (tsum_eq_sum (fun z hz => by rw [child_zero k q z hz,zero_mul])).symm

lemma variation_step (f : Space d → ℝ) (N k : ℕ) (q : Grid d) (E : Set (Space d)) :
    (removed f N k q).variation E + (rest f N k q).variation E ≤
      (incoming f N k q).variation E :=
  (jordan_step (incoming f N k q)).2.2 E

lemma outside {f : Space d → ℝ} (hf : Integrable f volume) {k N : ℕ} (h : k ≤ N) :
    ∀ q : Grid d, (incoming f N k q).variation (tsupport (hat k q))ᶜ = 0 := by
  induction h using Nat.decreasingInduction with
  | self =>
    intro q
    apply (VectorMeasure.variation_apply_eq_zero (isClosed_tsupport _).measurableSet.compl).mpr
    intro E hE hm
    rw [finest,withDensityᵥ_apply (hat_int hf N q) hm]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (hE hx),zero_mul]
  | of_succ k hk ih =>
    intro q
    apply (VectorMeasure.variation_apply_eq_zero (isClosed_tsupport _).measurableSet.compl).mpr
    intro E hE hm
    rw [coarser_apply f hk]
    apply Finset.sum_eq_zero
    intro z hz
    have hzero : (rest f N (k+1) z).variation (tsupport (hat (k+1) z))ᶜ = 0 := by
      apply le_antisymm _ bot_le
      exact le_trans (le_add_self) ((variation_step f N (k+1) z _).trans_eq (ih z))
    have hsub : E ⊆ (tsupport (hat (k+1) z))ᶜ :=
      hE.trans (compl_subset_compl.mpr (child_support k q z hz))
    rw [(VectorMeasure.variation_apply_eq_zero (isClosed_tsupport _).measurableSet.compl).mp
      hzero E hsub hm,mul_zero]

lemma split_apply (f : Space d → ℝ) (N k : ℕ) (q : Grid d) (E : Set (Space d)) :
    incoming f N k q E = rest f N k q E + removed f N k q E := by
  simp only [rest,FunLike.coe_sub,Pi.sub_apply,sub_add_cancel]

lemma expand {f : Space d → ℝ} (hf : Integrable f volume) {k N : ℕ} (h : k ≤ N)
    {E : Set (Space d)} (hE : MeasurableSet E) :
    ∀ q : Grid d, (∫ x in E, hat k q x * f x) =
      rest f N k q E + ∑ l ∈ Finset.Icc k N, row k l q (fun z => removed f N l z E) := by
  induction h using Nat.decreasingInduction with
  | self =>
    intro q
    rw [Finset.Icc_self,Finset.sum_singleton,row_diag,← split_apply,finest,
      withDensityᵥ_apply (hat_int hf N q) hE]
  | of_succ k hk ih =>
    intro q
    have hi : Finset.Icc k N = insert k (Finset.Icc (k+1) N) := by
      ext l
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [hi,Finset.sum_insert (by simp),row_diag,← add_assoc,← split_apply,coarser_apply f hk,
      refine_int hf k q E]
    simp_rw [ih,mul_add,Finset.mul_sum]
    rw [Finset.sum_add_distrib,Finset.sum_comm (s := children q) (t := Finset.Icc (k+1) N)]
    congr 1
    exact Finset.sum_congr rfl fun l _ => (row_step k l q _).symm

lemma rest_mass {g : Space d → ℝ} (hg : Integrable (gradient g) volume)
    (v : Space d) {k N : ℕ} (h : k ≤ N) (q : Grid d) :
    rest (fun x => inner ℝ v (gradient g x)) N k q univ =
      inner ℝ v (smoothMoment g k q) := by
  let f := fun x => inner ℝ v (gradient g x)
  have hx := expand (hg.const_inner v) h MeasurableSet.univ q
  have hzero (l : ℕ) (z : Grid d) : removed f N l z univ = 0 :=
    (jordan_step (incoming f N l z)).1
  have hm : (∫ x, hat k q x * f x) = rest f N k q univ := by
    change (∫ x in univ, hat k q x * f x) = rest f N k q univ +
      ∑ l ∈ Finset.Icc k N, row k l q (fun z => removed f N l z univ) at hx
    simpa only [Measure.restrict_univ,row,hzero,mul_zero,tsum_zero,Finset.sum_const_zero,
      add_zero] using hx
  have hi : Integrable (fun x => hat k q x • gradient g x) volume := by
    rw [hat_eq]
    exact R17.tensorHat_smul_integrable hg (scale_pos k) q
  change rest f N k q univ = _
  rw [← hm,smoothMoment,← integral_inner hi]
  simp only [real_inner_smul_right,f]

/-- A finite selection of parent hats has sum at most one. -/
lemma subpartition (k : ℕ) (S : Finset (Grid d)) (x : Space d) :
    ∑ q ∈ S, hat k q x ≤ 1 := by
  simp_rw [hat_eq]
  exact R17.finite_tensorHats_subpartition _ _ _

lemma columns (k : ℕ) (x : Space d) :
    ∑' q : Grid d, ENNReal.ofReal (hat k q x) ≤ 1 := by
  apply ENNReal.summable.tsum_le_of_sum_le
  intro S
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hat_nn _ _ _)]
  exact (ENNReal.ofReal_le_ofReal (subpartition k S x)).trans_eq ENNReal.ofReal_one

def massTotal (m : Grid d → Signed d) : ℝ≥0∞ := ∑' q, (m q).variation univ

lemma split_grid (f : Space d → ℝ) (N k : ℕ) :
    massTotal (removed f N k) + massTotal (rest f N k) ≤ massTotal (incoming f N k) := by
  unfold massTotal
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun q => variation_step f N k q univ

lemma transfer_grid (f : Space d → ℝ) {N k : ℕ} (h : k < N) :
    massTotal (incoming f N k) ≤ massTotal (rest f N (k+1)) := by
  let b := fun z => (rest f N (k+1) z).variation univ
  let w := fun q z : Grid d => ENNReal.ofReal (hat k q (node (k+1) z))
  have hp (q : Grid d) : (incoming f N k q).variation univ ≤ ∑' z, w q z * b z := by
    rw [coarser f h]
    apply (VectorMeasure.variation_finsetSum_le (children q)
      (fun z => hat k q (node (k+1) z) • rest f N (k+1) z) univ).trans
    simp only [FunLike.coe_sum,Finset.sum_apply,variation_scale _ (hat_nn _ _ _)]
    exact ENNReal.sum_le_tsum _
  apply (ENNReal.tsum_le_tsum hp).trans
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro z
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left bot_le (columns k (node (k+1) z))

lemma finest_grid {f : Space d → ℝ} (hf : Integrable f volume) (N : ℕ) :
    massTotal (incoming f N N) ≤ ENNReal.ofReal (∫ x, ‖f x‖) := by
  apply ENNReal.summable.tsum_le_of_sum_le
  intro S
  have he (q : Grid d) : (incoming f N N q).variation univ =
      ENNReal.ofReal (∫ x, hat N q x * ‖f x‖) := by
    rw [finest,Measure.variation_withDensityᵥ (hat_int hf N q),
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hat_int hf N q)]
    simp_rw [norm_mul,Real.norm_of_nonneg (hat_nn _ _ _)]
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    integral_nonneg (fun x => mul_nonneg (hat_nn _ _ _) (norm_nonneg _))),
    ← integral_finsetSum _ (fun q _ => hat_int hf.norm N q)]
  apply ENNReal.ofReal_le_ofReal
  apply integral_mono (integrable_finsetSum _ (fun q _ => hat_int hf.norm N q)) hf.norm
  intro x
  change (∑ i ∈ S,hat N i x * ‖f x‖) ≤ ‖f x‖
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (subpartition N S x)

/-- Keep the current remainders in the budget until the final telescoping step. -/
lemma total {f : Space d → ℝ} (hf : Integrable f volume) {k N : ℕ} (h : k ≤ N) :
    (∑ l ∈ Finset.Icc k N, massTotal (removed f N l)) + massTotal (rest f N k) ≤
      ENNReal.ofReal (∫ x, ‖f x‖) := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [Finset.Icc_self,Finset.sum_singleton]
    exact (split_grid f N N).trans (finest_grid hf N)
  | of_succ k hk ih =>
    have hi : Finset.Icc k N = insert k (Finset.Icc (k+1) N) := by
      ext l
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [hi,Finset.sum_insert (by simp),add_comm (massTotal (removed f N k)),add_assoc]
    exact (add_le_add le_rfl ((split_grid f N k).trans (transfer_grid f hk))).trans ih

def directionCount (d : ℕ) : ℕ := d + (fixedNet d).val.card * ((d-1)+(d-1)+1)

lemma count_le {V : Finset (Space d)} {u : Space d → Fin (d-1) → Space d}
    (hv : DirectionSet V u) : V.card ≤ directionCount d := by
  let A := (fixedNet d).val
  let T := fun n => directions n (u n)
  have hs : V ⊆ (Finset.univ.image (axis (d := d))) ∪ (A.biUnion T) := by
    intro v h
    rcases (hv.2 v).mp h with ⟨i,rfl⟩|⟨n,hn,ht⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n,hn,ht⟩)
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (add_le_add ?_ (Finset.card_biUnion_le_card_mul A T ((d-1)+(d-1)+1) ?_)))
  · exact Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin _))
  intro n _
  unfold T directions
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) _)
  all_goals exact Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin _))

lemma length_le {V : Finset (Space d)} {u : Space d → Fin (d-1) → Space d}
    (hv : DirectionSet V u) {v : Space d} (h : v ∈ V) : ‖v‖ ≤ 2 := by
  rcases (hv.2 v).mp h with ⟨i,rfl⟩|⟨n,hn,ht⟩
  · have he : axis i = EuclideanSpace.single i (1:ℝ) := by
      ext j
      simp [axis,PiLp.ofLp_single,Pi.single_apply,eq_comm]
    rw [he,(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i]
    norm_num
  have hf := hv.1 n hn
  have hu (i) : ‖u n i‖ = 1 := by
    have hi := hf.2.2 i i
    rw [real_inner_self_eq_norm_sq,if_pos rfl] at hi
    nlinarith [norm_nonneg (u n i)]
  rcases Finset.mem_insert.mp ht with rfl|ht'
  · rw [hf.1]
    norm_num
  rcases Finset.mem_union.mp ht' with hp|hm
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (norm_add_le _ _).trans (by rw [hf.1,hu]; norm_num)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
  exact (norm_sub_le _ _).trans (by rw [hf.1,hu]; norm_num)

lemma total_direction {g : Space d → ℝ} (hg : Integrable (gradient g) volume)
    (v : Space d) (hv : ‖v‖ ≤ 2) {N : ℕ} (hn : 1 ≤ N) :
    (∑ l ∈ Finset.Icc 1 N, massTotal (removed (fun x => inner ℝ v (gradient g x)) N l))
      ≤ ENNReal.ofReal 2 * eLpNorm (gradient g) 1 volume := by
  refine (le_self_add.trans (total (hg.const_inner v) hn)).trans ?_
  rw [l1_formula hg,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  apply integral_mono (hg.const_inner v).norm (hg.norm.const_mul 2)
  intro x
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

end ScalarRecursion

open ScalarRecursion

/-- Lemma 5.2 with the scalar cancellation construction of §5. The bound on
the total cancellation depends only on the dimension. The local estimate uses
the charge of the same pieces and the masses of the neighboring hats. -/
theorem lemma_5_2 (hd : 2 ≤ d) :
    ∃ Cβ : ℝ, 0 < Cβ ∧ ∀ (B ρ δ : ℝ), 0 < ρ → 0 < δ →
    ∀ ψ : Space d → ℝ, Mollifier ψ →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Set (Pair d)) (g : Space d → ℝ) (r₀ : ℝ) (N : ℕ)
      (V : Finset (Space d)) (u : Space d → Fin (d - 1) → Space d),
      Family B ρ δ F → F.Finite → Test g → r₀ ∈ Ioc 0 1 → LastLevel r₀ N →
      DirectionSet V u →
      ∃ R β : Pieces d, CancellationRecursion g V N R β ∧ Cancellation g V N R β ∧
        (∑ v ∈ V, ∑ l ∈ Finset.Icc 1 N, ∑' z : Grid d, (β v l z).variation univ) ≤
          ENNReal.ofReal Cβ * eLpNorm (gradient g) 1 volume ∧
        ∀ k ∈ Finset.Icc 1 N, ∀ p : Grid d,
          (∫ x in cell k p, ‖gradient (smooth ψ g k) x‖ + (scale k)⁻¹ *
            oscillation F r₀ N k ψ g x) ≤ C * (charge V N k p β + localMass g k p) := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  refine ⟨((directionCount d : ℝ)+1)*2,by positivity,?_⟩
  intro B ρ δ hρ hδ ψ hψ
  obtain ⟨C,hC,hlocal⟩ := local_oscillation_of_cancellation hd B ρ δ hρ hδ ψ hψ
  refine ⟨C,hC,?_⟩
  intro F g r₀ N V u hF hf hg hr hn hv
  obtain ⟨K,hK⟩ := R17.smooth_compact_lipschitz
    (show ContDiff ℝ 1 g from hg.1.of_le (by norm_num)) hg.2
  have hi := R136.bv_gradient_compact_integrable hK hg.2
  let f := fun v x : Space d => inner ℝ v (gradient g x)
  let R : Pieces d := fun v => rest (f v) N
  let β : Pieces d := fun v => removed (f v) N
  have hrec : CancellationRecursion g V N R β := by
    intro v _ k hk q
    exact ⟨incoming (f v) N k q,recursion (hi.const_inner v) (Finset.mem_Icc.mp hk).2 q,
      rfl,rfl⟩
  have hdec : Cancellation g V N R β := by
    intro v _ k hk q
    have hle := (Finset.mem_Icc.mp hk).2
    have hs := jordan_step (incoming (f v) N k q)
    refine ⟨hs.2.1,rest_mass hi v hle q,signed_finite _,hs.1,?_,?_⟩
    · exact le_antisymm (le_self_add.trans ((hs.2.2 _).trans_eq
        (outside (hi.const_inner v) hle q))) bot_le
    intro E hE
    exact expand (hi.const_inner v) hle hE q
  have hv' : DirectionSetWithNet V (fixedNet d).val u :=
    ⟨(fixedNet d).property,hv.1,hv.2⟩
  refine ⟨R,β,hrec,hdec,?_,hlocal F g r₀ N V (fixedNet d).val u R β hF hf hg hr hn hv' hdec⟩
  apply (Finset.sum_le_sum (s := V) (fun v h => total_direction hi v (length_le hv h) hn.1)).trans
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hc : (V.card : ℝ) ≤ (directionCount d : ℝ) := by exact_mod_cast count_le hv
  linarith

end PTZ.R132
