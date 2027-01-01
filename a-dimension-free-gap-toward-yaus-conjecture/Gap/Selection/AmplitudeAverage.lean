module

public import Gap.Selection.AmplitudeCutoff
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff BigOperators Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ}

def cutoffEnergy (f : Amb n → ℝ) : ℝ :=
  (∫ x, f x^2 ∂round n) + ∫ x, ‖gradS f x‖^2 ∂round n

theorem cutoffEnergy_nonneg (f : Amb n → ℝ) : 0 ≤ cutoffEnergy f :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem cutoffEnergy_sum_le {B : ℝ} (hB : 0 ≤ B)
    (hDiff : ∀ L > 0, ∀ x, |deriv (amplitudeCutoff L) x| ≤ B/L)
    {v : Amb n → ℝ} (hv : ContDiff ℝ ∞ v) (J : ℕ) :
    (∑ j ∈ Finset.Icc J (2*J), amplitude j^2 *
      cutoffEnergy (amplitudeCutoff (amplitude j) ∘ v)) ≤ (16/3+B^2)*cutoffEnergy v := by
  let I := Finset.Icc J (2*J)
  let N := 2*J+1
  let F := fun j => amplitudeCutoff (amplitude j) ∘ v
  let s := fun j (x : Amb n) => amplitude j^2 * (F j x)^2
  let g := fun j (x : Amb n) => amplitude j^2 * ‖gradS (F j) x‖^2
  have hF (j : ℕ) : ContDiff ℝ ∞ (F j) := (amplitudeCutoff_smooth _).comp hv
  have hs (j : ℕ) : Integrable (s j) (round n) :=
    ((Smoothing.round_param n).integrable ((hF j).continuous.pow 2)).const_mul _
  have hg (j : ℕ) : Integrable (g j) (round n) :=
    ((Smoothing.round_param n).integrable ((contDiff_gradS (hF j)).continuous.norm.pow 2)).const_mul _
  have hSub : I ⊆ Finset.range N := fun j hj => Finset.mem_range.mpr (by
    have hh := (Finset.mem_Icc.mp hj).2
    unfold N
    omega)
  have hsPoint (x : Amb n) : (∑ j ∈ I,s j x) ≤ (16/3)*v x^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (amplitude_cutoff_point_mass N (v x))
  have hgPoint (x : Amb n) : (∑ j ∈ I,g j x) ≤ B^2*‖gradS v x‖^2 := by
    have hEq (j : ℕ) :
        g j x = (amplitude j^2*(deriv (amplitudeCutoff (amplitude j)) (v x))^2)*‖gradS v x‖^2 := by
      unfold g F
      rw [gradS_comp_real (amplitudeCutoff_smooth _) hv, norm_smul,Real.norm_eq_abs,
        mul_pow, sq_abs,mul_assoc]
    simp_rw [hEq, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (amplitude_cutoff_point_gradient N (v x) hB hDiff)
  have hM : (∫ x, ∑ j ∈ I,s j x ∂round n) ≤ (16/3)*(∫ x, v x^2 ∂round n) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_finsetSum I (fun j _ => hs j))
      (((Smoothing.round_param n).integrable (hv.continuous.pow 2)).const_mul _) hsPoint
  have hG : (∫ x, ∑ j ∈ I,g j x ∂round n) ≤ B^2*(∫ x, ‖gradS v x‖^2 ∂round n) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_finsetSum I (fun j _ => hg j))
      (((Smoothing.round_param n).integrable ((contDiff_gradS hv).continuous.norm.pow 2)).const_mul _) hgPoint
  have hEq (j : ℕ) : amplitude j^2*cutoffEnergy (F j) = ∫ x,s j x ∂round n +
      ∫ x,g j x ∂round n := by
    unfold cutoffEnergy s g
    rw [mul_add, integral_const_mul,integral_const_mul]
  change (∑ j ∈ I, amplitude j^2*cutoffEnergy (F j)) ≤ _
  simp_rw [hEq]
  rw [Finset.sum_add_distrib, ← integral_finsetSum I (fun j _ => hs j),
    ← integral_finsetSum I (fun j _ => hg j)]
  refine (add_le_add hM hG).trans ?_
  unfold cutoffEnergy
  have hm : 0 ≤ ∫ x, v x^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  have he : 0 ≤ ∫ x, ‖gradS v x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  nlinarith only [mul_nonneg hm (sq_nonneg B),
    mul_nonneg he (show 0 ≤ (16/3:ℝ) by norm_num)]

theorem exists_small_amplitude_cutoffEnergy {J : ℕ} (hJ : 3 ≤ J)
    {v : Amb n → ℝ} (hv : ContDiff ℝ ∞ v) {B M : ℝ} (hB : 0 ≤ B)
    (hDiff : ∀ L > 0, ∀ x, |deriv (amplitudeCutoff L) x| ≤ B/L)
    (hM₀ : 0 ≤ M) (hM : (16/3+B^2)*cutoffEnergy v ≤ M) :
    ∃ j ∈ Finset.Icc J (2*J),
      amplitude j^2 * cutoffEnergy (amplitudeCutoff (amplitude j) ∘ v) ≤ M/(J:ℝ) := by
  let I := Finset.Icc J (2*J)
  let F j := amplitude j^2 * cutoffEnergy (amplitudeCutoff (amplitude j) ∘ v)
  have hI : I.Nonempty := ⟨J, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hcard : (I.card : ℝ) = J+1 := by
    have h : I.card = J+1 := by
      unfold I
      rw [Nat.card_Icc]
      omega
    exact_mod_cast h
  have hJ₀ : 0 < (J:ℝ) := by exact_mod_cast (by omega : 0 < J)
  change ∃ j ∈ I, F j ≤ M/(J:ℝ)
  have hSum : (∑ j ∈ I, F j) ≤ ∑ _j ∈ I, M/(J:ℝ) := by
    calc
      (∑ j ∈ I, F j) ≤ M := (cutoffEnergy_sum_le hB hDiff hv J).trans hM
      _ ≤ (J+1:ℝ)*(M/(J:ℝ)) := by
        have hE : (J:ℝ)*(M/(J:ℝ)) = M := by field_simp
        conv_lhs => rw [← hE]
        rw [add_mul,one_mul]
        exact le_add_of_nonneg_right (by positivity)
      _ = ∑ _j ∈ I, M/(J:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,hcard]
  obtain ⟨j,hj,hh⟩ := Finset.exists_le_of_sum_le hI
    (f := fun _ => -(M/(J:ℝ))) (g := fun j => -F j) (by
      rw [Finset.sum_neg_distrib,Finset.sum_neg_distrib]
      exact neg_le_neg hSum)
  exact ⟨j,hj,neg_le_neg_iff.mp hh⟩

theorem amplitude_gain_arithmetic {J j : ℕ} (hJ : 3 ≤ J) (hj : j ≤ 2*J)
    {M U : ℝ} (hM : 1 ≤ M) (hU : 0 ≤ U) (hUE : amplitude j^2*U ≤ M/(J:ℝ)) :
    amplitude j^2 * (2*(J:ℝ))^(7/8:ℝ) * U^(1-1/(2*(J:ℝ)) : ℝ) ≤
      (8*Real.exp 1*M)*(J:ℝ)^(-1/8 : ℝ) := by
  let L := amplitude j
  let R := (J:ℝ)
  let a := (1-1/(2*R):ℝ)
  have hL : 0 < L := amplitude_pos j
  have hR : 3 ≤ R := by dsimp [R]; exact_mod_cast hJ
  have hR₀ : 0 < R := by linarith
  have ha₁ : a ≤ 1 := sub_le_self _ (by positivity)
  have ha : 0 ≤ a := by
    unfold a
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hM₀ : 0 ≤ M := by linarith
  have hUE' : U ≤ M/(R * L^2) := by
    rw [← div_div, le_div_iff₀ (by positivity : 0 < L^2),mul_comm]
    exact hUE
  have hLpow : (L^2)^(1-a) ≤ 4 := by
    have hv : ((j:ℝ)*2)*(1-a) ≤ 2 := by
      have hJR : (j:ℝ) ≤ 2*R := by dsimp [R]; exact_mod_cast hj
      unfold a
      rw [sub_sub_cancel]
      have hh : (j:ℝ)*2 ≤ 2*(2*R) := by linarith
      field_simp
      linarith
    unfold L amplitude
    rw [← pow_mul, ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hv
      _ = _ := by norm_num
  have hMpow : M^a ≤ M := by
    calc
      _ ≤ M^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM ha₁
      _ = _ := Real.rpow_one _
  have hRpow : R^(1/(2*R):ℝ) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hR₀]
    apply Real.exp_le_exp.mpr
    rw [mul_one_div,div_le_one (by positivity)]
    linarith [Real.log_le_sub_one_of_pos hR₀]
  have h2pow : (2:ℝ)^(7/8:ℝ) ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  change L^2 * (2*R)^(7/8:ℝ) * U^a ≤ (8*Real.exp 1*M)*R^(-1/8:ℝ)
  calc
    _ ≤ L^2 * (2*R)^(7/8:ℝ) * (M/(R*L^2))^a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU hUE' ha) (by positivity)
    _ = ((L^2)^(1-a) * (2:ℝ)^(7/8:ℝ) * M^a * R^(1/(2*R):ℝ)) * R^(-1/8:ℝ) := by
      have hLsub := Real.rpow_sub (show 0 < L^2 by positivity) (1:ℝ) a
      rw [Real.rpow_one] at hLsub
      have he : (7/8:ℝ)-a = (1/(2*R) : ℝ)+(-1/8) := by unfold a; ring
      have hRsub := Real.rpow_sub hR₀ (7/8:ℝ) a
      rw [he, Real.rpow_add hR₀] at hRsub
      rw [Real.div_rpow hM₀ (by positivity), Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hR₀.le,
        Real.mul_rpow hR₀.le (by positivity), hLsub]
      calc
        _ = (L^2/(L^2)^a) * (2:ℝ)^(7/8:ℝ) * M^a * (R^(7/8:ℝ)/R^a) := by
          field_simp [(Real.rpow_pos_of_pos hR₀ a).ne',
            (Real.rpow_pos_of_pos (sq_pos_of_pos hL) a).ne']
          <;> ring
        _ = _ := by rw [← hRsub]; ring
    _ ≤ (8*Real.exp 1*M)*R^(-1/8:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ 4*2*M*Real.exp 1 := by gcongr
        _ = _ := by ring

end YauGap.Selection
