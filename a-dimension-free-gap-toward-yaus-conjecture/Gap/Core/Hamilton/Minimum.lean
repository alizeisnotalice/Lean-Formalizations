module
public import Gap.Core.Hamilton.Radial
public import Gap.Core.Hamilton.Extrema

/-! # A radial minimum controls transverse directions, including both poles -/

@[expose] public noncomputable section
open Set
namespace YauGap.Heat.Hamilton
variable {n : ℕ} {t r L : ℝ}

theorem W_lower (hn : 0 < n) (ht : 0 < t) (hL : L ≤ 0)
    (h : ∀ z ∈ Icc (0:ℝ) 1, L ≤ H n t z) (hr : r ∈ Icc (0:ℝ) 1) : L ≤ W n t r := by
  have hc : ContinuousOn (W n t) (Icc (0:ℝ) 1) :=
    fun z hz => (dr_W hn ht hz.1).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn ⟨r,hr⟩ hc
  refine le_trans ?_ (hm hr)
  by_contra! hw
  have hap : 0 < a z*p n t z := by
    have he := hw.trans_le (h z hz)
    unfold W H at he
    linarith
  have ha : 0 ≤ a z := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  have hp : 0 < p n t z := pos_of_mul_pos_right hap ha
  have haz : 0 < a z := pos_of_mul_pos_left hap hp.le
  have hi : z ∈ Ioo (0:ℝ) 1 :=
    ⟨pos_of_mul_pos_left haz (sub_nonneg.mpr hz.2), sub_pos.mp (pos_of_mul_pos_right haz hz.1)⟩
  have hd := interior_zero hi hm (dr_W hn ht hz.1)
  apply (hw.trans_le hL).not_ge
  rw [W,← sub_eq_zero.mp hd,← mul_assoc,← sq]
  exact mul_nonneg (sq_nonneg _) hp.le

theorem pole_drift (hr : r ∈ Icc (0:ℝ) 1) (hm : IsMinOn (H n t) (Icc 0 1) r)
    (hn : 0 < n) (ht : 0 < t) (he : r = 0 ∨ r = 1) : 0 ≤ b r * Hr n t r := by
  rcases he with rfl|rfl
  · have h : 0 ≤ Hr n t 0 := by
      by_contra! hd
      obtain ⟨y,hy,hy'⟩ := decrease_right zero_lt_one (dr_H hn ht hr.1) hd
      exact hy'.not_ge (hm (Ioo_subset_Icc_self hy))
    exact mul_nonneg (by norm_num [b]) h
  · have h : Hr n t 1 ≤ 0 := by
      by_contra! hd
      obtain ⟨y,hy,hy'⟩ := decrease_left zero_lt_one (dr_H hn ht hr.1) hd
      exact hy'.not_ge (hm (Ioo_subset_Icc_self hy))
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num [b]) h

theorem minimum_evolution (hn : 0 < n) (ht : 0 < t) (hr : r ∈ Icc (0:ℝ) 1)
    (hm : IsMinOn (H n t) (Icc 0 1) r) (hneg : H n t r ≤ 0) :
    2*H n t r ^ 2 ≤ (n:ℝ)*Ht n t r := by
  rw [evolution_H hn ht]
  have hm1 : 0 ≤ m n - 1 := by simp [m]
  have hm0 : 0 ≤ m n := by linarith
  by_cases hi : r ∈ Ioo (0:ℝ) 1
  · have hz := interior_zero hi hm (dr_H hn ht hr.1)
    have hzz := interior_second_nonneg hi hm (fun _ hz' => dr_H hn ht hz'.1) (dr_Hr hn ht hr.1)
    have ha : 0 < a r := mul_pos hi.1 (sub_pos.mpr hi.2)
    have hw := W_lower hn ht hneg (fun _ hz' => hm hz') hr
    unfold H W at hw
    have hp : p n t r ≤ 0 := le_of_mul_le_mul_left (by linarith : a r*p n t r ≤ a r*0) ha
    rw [hz,mul_zero]
    linarith [mul_nonneg ha.le hzz,mul_nonpos_of_nonneg_of_nonpos (div_nonneg hm1 (by norm_num : (0:ℝ) ≤ 2)) hp]
  · have he : r = 0 ∨ r = 1 := by
      rw [mem_Ioo] at hi
      exact or_iff_not_imp_left.mpr fun hne =>
        hr.2.eq_or_lt.resolve_right fun hv => hi ⟨hr.1.lt_of_ne (Ne.symm hne), hv⟩
    have ha : a r = 0 := by rcases he with rfl|rfl <;> norm_num [a]
    have hb := pole_drift hr hm hn ht he
    have hiden : b r*Hr n t r = 3/4*p n t r - H n t r := by
      unfold Hr H
      rw [ha]
      have hb2 : b r ^ 2 = 1/4 := by linarith [ab r]
      linear_combination 3*p n t r*hb2
    rw [ha,zero_mul,mul_zero,zero_mul,add_zero,mul_assoc]
    rcases le_total (p n t r) 0 with hp|hp
    · linarith [mul_nonneg hm0 hb,mul_nonpos_of_nonneg_of_nonpos (div_nonneg hm1 (by norm_num : (0:ℝ) ≤ 2)) hp]
    · rw [hiden]
      nlinarith only [mul_nonneg hm0 hp,hp,mul_nonpos_of_nonneg_of_nonpos hm0 hneg]

end YauGap.Heat.Hamilton
