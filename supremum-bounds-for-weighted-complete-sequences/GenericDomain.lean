module

public import R368.ActualPaper
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

/-!
# Proposition 5.1 for general reconstruction data

The norm and completeness arguments are adapted from R368.CoeffDomain.
The rank-one expansion below works for the actual input weights and synthesis
vectors, with no prescribed rate for the tails of the series.
-/

namespace R368

open scoped InnerProductSpace BigOperators ENNReal

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The hypotheses used by the domain argument, in real-supremum notation. -/
structure GenericReconData (f : ℕ → H) (A : ℝ) where
  w : ℕ → ℝ
  u : ℕ → H
  w_pos : ∀ n, 0 < w n
  real_sup_lower_bound : ∀ {x : H}, inCoeffDomain (𝕜 := 𝕜) f w x →
    Real.sqrt A * ‖x‖ ≤ coeffNorm (𝕜 := 𝕜) f w x
  summable_norm_u : Summable (fun n => ‖u n‖)
  hasSum_recon : ∀ x, inCoeffDomain (𝕜 := 𝕜) f w x →
    HasSum (fun n => ((w n : 𝕜) * ⟪f n, x⟫_𝕜) • u n) x

/-- A pointwise rank-one expansion with summable operator norm bounds
converges in operator norm to the given map. -/
theorem compact_of_reconstruction [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (i : E →L[𝕜] H) (a : ℕ → E →L[𝕜] 𝕜) (ha : ∀ n, ‖a n‖ ≤ 1)
    (u : ℕ → H) (hu : Summable (fun n => ‖u n‖))
    (h : ∀ x : E, HasSum (fun n => a n x • u n) (i x)) : IsCompactOperator i := by
  let T : ℕ → E →L[𝕜] H := fun n => (a n).smulRight (u n)
  have hT : Summable T := by
    refine hu.of_norm_bounded fun n => ?_
    change ‖(a n).smulRight (u n)‖ ≤ ‖u n‖
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha n)
  have heq : (∑' n, T n) = i := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : HasSum (fun n => a n x • u n) ((∑' n, T n) x) :=
      (ContinuousLinearMap.apply 𝕜 H x).hasSum hT.hasSum
    exact hx.unique (h x)
  have hsum : HasSum T i := by
    rw [← heq]
    exact hT.hasSum
  have hcompact (n : ℕ) : IsCompactOperator (T n) := by
    have hc : IsCompactOperator (a n) := (isCompactOperator_id (E := 𝕜)).comp_clm (a n)
    have hcont : Continuous (fun z : 𝕜 => z • u n) := continuous_id.smul continuous_const
    exact hc.continuous_comp hcont
  let S : ℕ → E →L[𝕜] H := fun N => ∑ n ∈ Finset.range N, T n
  have hpartial (N : ℕ) : IsCompactOperator (S N) := by
    induction N with
    | zero =>
      have hzero : S 0 = 0 := by simp [S]
      rw [hzero]
      exact isCompactOperator_zero
    | succ N ih =>
      have hsucc : S (N + 1) = S N + T N := Finset.sum_range_succ _ _
      rw [hsucc]
      exact ih.add (hcompact N)
  exact isCompactOperator_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)

/-- The coefficient domain `D_∞` associated to a `GenericReconData` structure `D`. -/
@[ext]
structure GenericDomain {f : ℕ → H} {A : ℝ} (D : GenericReconData (𝕜 := 𝕜) f A) where
  /-- Underlying vector in `H`. -/
  val : H
  /-- Proof that the weighted inner products are bounded. -/
  mem : inCoeffDomain (𝕜 := 𝕜) f D.w val

namespace GenericDomain

variable {f : ℕ → H} {A : ℝ} {D : GenericReconData (𝕜 := 𝕜) f A}

instance : Zero (GenericDomain D) where
  zero := ⟨0, ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩⟩

instance : Add (GenericDomain D) where
  add x y := ⟨x.val + y.val, by
    refine ⟨coeffNorm (𝕜 := 𝕜) f D.w x.val + coeffNorm (𝕜 := 𝕜) f D.w y.val, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [inner_add_right]
    calc D.w n * ‖⟪f n, x.val⟫_𝕜 + ⟪f n, y.val⟫_𝕜‖
        ≤ D.w n * (‖⟪f n, x.val⟫_𝕜‖ + ‖⟪f n, y.val⟫_𝕜‖) := by
          gcongr
          · exact le_of_lt (D.w_pos n)
          · exact norm_add_le _ _
      _ = D.w n * ‖⟪f n, x.val⟫_𝕜‖ + D.w n * ‖⟪f n, y.val⟫_𝕜‖ := by ring
      _ ≤ coeffNorm (𝕜 := 𝕜) f D.w x.val + coeffNorm (𝕜 := 𝕜) f D.w y.val :=
          add_le_add (le_coeffNorm f D.w x.val x.mem n) (le_coeffNorm f D.w y.val y.mem n)⟩

instance : Neg (GenericDomain D) where
  neg x := ⟨-x.val, by
    obtain ⟨M, hM⟩ := x.mem
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [inner_neg_right, norm_neg]
    exact hM ⟨n, rfl⟩⟩

instance : Sub (GenericDomain D) where
  sub x y := ⟨x.val - y.val, by
    have h := (x + (-y)).mem
    rw [sub_eq_add_neg]
    exact h⟩

instance : SMul 𝕜 (GenericDomain D) where
  smul c x := ⟨c • x.val, by
    refine ⟨‖c‖ * coeffNorm (𝕜 := 𝕜) f D.w x.val, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [inner_smul_right, norm_mul]
    calc D.w n * (‖c‖ * ‖⟪f n, x.val⟫_𝕜‖)
        = ‖c‖ * (D.w n * ‖⟪f n, x.val⟫_𝕜‖) := by ring
      _ ≤ ‖c‖ * coeffNorm (𝕜 := 𝕜) f D.w x.val := by
          gcongr; exact le_coeffNorm f D.w x.val x.mem n⟩

instance : AddCommGroup (GenericDomain D) where
  add_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  zero_add x := by ext; exact zero_add x.val
  add_zero x := by ext; exact add_zero x.val
  neg_add_cancel x := by ext; exact neg_add_cancel x.val
  add_comm x y := by ext; exact add_comm x.val y.val
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg x.val y.val
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module 𝕜 (GenericDomain D) where
  one_smul x := by ext; exact one_smul 𝕜 x.val
  mul_smul a b x := by ext; exact mul_smul a b x.val
  smul_zero a := by ext; exact smul_zero a
  smul_add a x y := by ext; exact smul_add a x.val y.val
  add_smul a b x := by ext; exact add_smul a b x.val
  zero_smul x := by ext; exact zero_smul 𝕜 x.val

noncomputable instance : Norm (GenericDomain D) where
  norm x := coeffNorm (𝕜 := 𝕜) f D.w x.val

lemma norm_def (x : GenericDomain D) : ‖x‖ = coeffNorm (𝕜 := 𝕜) f D.w x.val := rfl

lemma val_sub (x y : GenericDomain D) : (x - y).val = x.val - y.val := rfl

lemma norm_nonneg' (x : GenericDomain D) : 0 ≤ ‖x‖ :=
  coeffNorm_nonneg f D.w (fun n => le_of_lt (D.w_pos n)) x.val x.mem

lemma norm_zero' : ‖(0 : GenericDomain D)‖ = 0 := by
  refine le_antisymm ?_ (norm_nonneg' 0)
  exact coeffNorm_le_of_forall_le f D.w 0 fun n => by simp

lemma norm_add_le' (x y : GenericDomain D) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  refine coeffNorm_le_of_forall_le f D.w (x.val + y.val) fun n => ?_
  rw [inner_add_right]
  calc D.w n * ‖⟪f n, x.val⟫_𝕜 + ⟪f n, y.val⟫_𝕜‖
      ≤ D.w n * (‖⟪f n, x.val⟫_𝕜‖ + ‖⟪f n, y.val⟫_𝕜‖) := by
        gcongr
        · exact le_of_lt (D.w_pos n)
        · exact norm_add_le _ _
    _ = D.w n * ‖⟪f n, x.val⟫_𝕜‖ + D.w n * ‖⟪f n, y.val⟫_𝕜‖ := by ring
    _ ≤ ‖x‖ + ‖y‖ := add_le_add (le_coeffNorm f D.w x.val x.mem n) (le_coeffNorm f D.w y.val y.mem n)

lemma norm_smul' (c : 𝕜) (x : GenericDomain D) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine coeffNorm_le_of_forall_le f D.w (c • x.val) fun n => ?_
    rw [inner_smul_right, norm_mul]
    calc D.w n * (‖c‖ * ‖⟪f n, x.val⟫_𝕜‖)
        = ‖c‖ * (D.w n * ‖⟪f n, x.val⟫_𝕜‖) := by ring
      _ ≤ ‖c‖ * ‖x‖ := by gcongr; exact le_coeffNorm f D.w x.val x.mem n
  · by_cases hc : c = 0
    · subst hc; simp [norm_zero']
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      change ‖c‖ * coeffNorm (𝕜 := 𝕜) f D.w x.val ≤ coeffNorm (𝕜 := 𝕜) f D.w (c • x.val)
      have hdiv : coeffNorm (𝕜 := 𝕜) f D.w x.val ≤ coeffNorm (𝕜 := 𝕜) f D.w (c • x.val) / ‖c‖ := by
        refine coeffNorm_le_of_forall_le f D.w x.val fun n => ?_
        have h := le_coeffNorm f D.w (c • x.val) (c • x).mem n
        rw [inner_smul_right, norm_mul] at h
        rw [le_div_iff₀' hcpos]
        linarith
      exact (le_div_iff₀' hcpos).mp hdiv

/-- The `NormedSpace.Core` instance for `GenericDomain D`. -/
def core [CompleteSpace H] (hA : 0 < A) : NormedSpace.Core 𝕜 (GenericDomain D) where
  norm_nonneg := norm_nonneg'
  norm_eq_zero_iff := fun x => by
    constructor
    · intro hx
      have h0 := D.real_sup_lower_bound x.mem
      have hx' : coeffNorm (𝕜 := 𝕜) f D.w x.val = 0 := hx
      rw [hx'] at h0
      have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
      have hn : ‖x.val‖ = 0 := by nlinarith [norm_nonneg x.val]
      exact GenericDomain.ext (norm_eq_zero.mp hn)
    · rintro rfl; exact norm_zero'
  norm_triangle := norm_add_le'
  norm_smul := norm_smul'

end GenericDomain

set_option maxHeartbeats 800000 in
/-- The weighted domain is Banach and embeds compactly for every reconstruction
satisfying the lower bound and the summability of the synthesis vectors. -/
theorem genericDomain_banach_and_compact [CompleteSpace H] {f : ℕ → H} {A : ℝ}
    (D : GenericReconData (𝕜 := 𝕜) f A) (hA : 0 < A) :
    letI : NormedAddCommGroup (GenericDomain D) := NormedAddCommGroup.ofCore (GenericDomain.core (D := D) hA)
    letI : NormedSpace 𝕜 (GenericDomain D) := NormedSpace.ofCore (GenericDomain.core (D := D) hA)
    CompleteSpace (GenericDomain D) ∧
    ∃ (ι : GenericDomain D →L[𝕜] H),
      (∀ x, ι x = x.val) ∧
      ‖ι‖ ≤ (Real.sqrt A)⁻¹ ∧
      IsCompactOperator ι := by
  letI : NormedAddCommGroup (GenericDomain D) := NormedAddCommGroup.ofCore (GenericDomain.core (D := D) hA)
  letI : NormedSpace 𝕜 (GenericDomain D) := NormedSpace.ofCore (GenericDomain.core (D := D) hA)
  have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hnorm_eq : ∀ x : GenericDomain D, ‖x‖ = coeffNorm (𝕜 := 𝕜) f D.w x.val := fun _ => rfl
  have hnorm_val_le : ∀ x : GenericDomain D, ‖x.val‖ ≤ (Real.sqrt A)⁻¹ * ‖x‖ := fun x => by
    have h0 := D.real_sup_lower_bound x.mem
    rw [hnorm_eq]
    calc ‖x.val‖
        = (Real.sqrt A)⁻¹ * (Real.sqrt A * ‖x.val‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsqrt), one_mul]
      _ ≤ (Real.sqrt A)⁻¹ * coeffNorm (𝕜 := 𝕜) f D.w x.val := by gcongr
  -- 1. Completeness (Banach space)
  have hcomplete : CompleteSpace (GenericDomain D) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    have hu_H : CauchySeq (fun j => (u j).val) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε * Real.sqrt A) (mul_pos hε hsqrt)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hd : ‖u m - u n‖ < ε * Real.sqrt A := by
        simpa [dist_eq_norm] using hN m hm n hn
      rw [dist_eq_norm]
      calc ‖(u m).val - (u n).val‖
          = ‖(u m - u n).val‖ := rfl
        _ ≤ (Real.sqrt A)⁻¹ * ‖u m - u n‖ := hnorm_val_le (u m - u n)
        _ < (Real.sqrt A)⁻¹ * (ε * Real.sqrt A) := by gcongr
        _ = ε := by field_simp [ne_of_gt hsqrt]
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hu_H
    -- Uniform Cauchy bound gives x ∈ D_∞ and ‖u j - x‖_w → 0
    have htail_bound : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n : ℕ,
        D.w n * ‖⟪f n, (u m).val - x⟫_𝕜‖ ≤ ε := by
      intro ε hε
      rw [Metric.cauchySeq_iff] at hu
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n => ?_⟩
      have hle_j : ∀ j ≥ N, D.w n * ‖⟪f n, (u m).val - (u j).val⟫_𝕜‖ ≤ ε := by
        intro j hj
        have hd : coeffNorm (𝕜 := 𝕜) f D.w (u m - u j).val ≤ ε :=
          le_of_lt (by simpa [dist_eq_norm, hnorm_eq] using hN m hm j hj)
        exact (le_coeffNorm f D.w (u m - u j).val (u m - u j).mem n).trans hd
      have htend : Filter.Tendsto (fun j => D.w n * ‖⟪f n, (u m).val - (u j).val⟫_𝕜‖)
          Filter.atTop (nhds (D.w n * ‖⟪f n, (u m).val - x⟫_𝕜‖)) := by
        have hcont : Continuous (fun z : H => D.w n * ‖⟪f n, (u m).val - z⟫_𝕜‖) :=
          continuous_const.mul ((continuous_const.inner (continuous_const.sub continuous_id)).norm)
        exact hcont.tendsto x |>.comp hx_lim
      exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hle_j⟩)
    have hx_mem : inCoeffDomain (𝕜 := 𝕜) f D.w x := by
      obtain ⟨N, hN⟩ := htail_bound 1 (by norm_num)
      refine ⟨‖u N‖ + 1, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      have heq : ⟪f n, x⟫_𝕜 = ⟪f n, (u N).val⟫_𝕜 - ⟪f n, (u N).val - x⟫_𝕜 := by
        rw [← inner_sub_right]; congr 1; abel
      rw [heq]
      calc D.w n * ‖⟪f n, (u N).val⟫_𝕜 - ⟪f n, (u N).val - x⟫_𝕜‖
          ≤ D.w n * (‖⟪f n, (u N).val⟫_𝕜‖ + ‖⟪f n, (u N).val - x⟫_𝕜‖) := by
            gcongr; exact le_of_lt (D.w_pos n); exact norm_sub_le _ _
        _ = D.w n * ‖⟪f n, (u N).val⟫_𝕜‖ + D.w n * ‖⟪f n, (u N).val - x⟫_𝕜‖ := by ring
        _ ≤ ‖u N‖ + 1 := by
            rw [hnorm_eq]
            exact add_le_add (le_coeffNorm f D.w (u N).val (u N).mem n) (hN N le_rfl n)
    refine ⟨⟨x, hx_mem⟩, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := htail_bound (ε / 2) (by linarith)
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, hnorm_eq]
    have hle : coeffNorm (𝕜 := 𝕜) f D.w ((u m).val - x) ≤ ε / 2 :=
      coeffNorm_le_of_forall_le f D.w ((u m).val - x) (hN m hm)
    change coeffNorm (𝕜 := 𝕜) f D.w ((u m).val - x) < ε
    linarith
  -- 2. Bounded inclusion ι : GenericDomain D →L[𝕜] H
  let incl : GenericDomain D →L[𝕜] H :=
    LinearMap.mkContinuous
      { toFun := fun x => x.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt A)⁻¹
      hnorm_val_le
  have hnorm_incl : ‖incl‖ ≤ (Real.sqrt A)⁻¹ :=
    LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (le_of_lt hsqrt)) hnorm_val_le
  -- 3. The coordinate functionals have norm at most one.
  let coeffCLM : ℕ → GenericDomain D →L[𝕜] 𝕜 := fun n =>
    LinearMap.mkContinuous
      { toFun := fun x : GenericDomain D => (D.w n : 𝕜) * ⟪f n, x.val⟫_𝕜
        map_add' := fun x y => by
          change (D.w n : 𝕜) * ⟪f n, x.val + y.val⟫_𝕜 = _
          rw [inner_add_right, mul_add]
        map_smul' := fun c x => by
          change (D.w n : 𝕜) * ⟪f n, c • x.val⟫_𝕜 = c • ((D.w n : 𝕜) * ⟪f n, x.val⟫_𝕜)
          rw [inner_smul_right, smul_eq_mul]; ring }
      1
      (fun x => by
        change ‖(D.w n : 𝕜) * ⟪f n, x.val⟫_𝕜‖ ≤ 1 * ‖x‖
        rw [one_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (D.w_pos n), hnorm_eq]
        exact le_coeffNorm f D.w x.val x.mem n)
  have hcoeff (n : ℕ) : ‖coeffCLM n‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖(D.w n : 𝕜) * ⟪f n, x.val⟫_𝕜‖ ≤ 1 * ‖x‖
    rw [one_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (D.w_pos n), hnorm_eq]
    exact le_coeffNorm f D.w x.val x.mem n
  have hcompact : IsCompactOperator incl :=
    compact_of_reconstruction incl coeffCLM hcoeff D.u D.summable_norm_u
      (fun x => D.hasSum_recon x.val x.mem)
  exact ⟨hcomplete, incl, fun _ => rfl, hnorm_incl, hcompact⟩

end R368
