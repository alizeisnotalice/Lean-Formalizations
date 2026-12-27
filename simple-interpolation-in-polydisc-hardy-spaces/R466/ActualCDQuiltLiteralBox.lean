module

public import R466.ActualCDQuiltGeometry

@[expose] public section

/-! The preceding recursive box probability is exactly the Lebesgue packing
test on actual dyadic rectangles. -/
namespace R466.CD
noncomputable section
open Classical Set MeasureTheory
open scoped ENNReal BigOperators

lemma bitInterval_nonempty (a : List Bool) : (bitInterval a).Nonempty := by
  refine ⟨(bitsCode a:ℝ)/2^a.length, le_rfl,?_⟩
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

lemma bitInterval_subset_iff {a b : List Bool} :
    bitInterval b ⊆ bitInterval a ↔ a <+: b := by
  constructor
  · intro h
    have hlen : a.length ≤ b.length := by
      by_contra hh
      have hm := measure_mono (μ:=volume) h
      rw [bitInterval_length,bitInterval_length] at hm
      have hm' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
      have hlt := pow_lt_pow_right_of_lt_one₀
        (show (0:ℝ)<2⁻¹ by norm_num) (show (2:ℝ)⁻¹<1 by norm_num) (lt_of_not_ge hh)
      exact (not_lt_of_ge hm') hlt
    let c := b.take a.length
    have hc : c.length=a.length := by simp [c,Nat.min_eq_left hlen]
    have hpre : c <+: b := List.take_prefix _ _
    have hcb := bitInterval_mono hpre
    have hac : a=c := by
      by_contra hn
      obtain ⟨x,hx⟩ := bitInterval_nonempty b
      exact Set.disjoint_left.mp (bitInterval_disjoint hc.symm hn) (h hx) (hcb hx)
    simpa [hac] using hpre
  · exact bitInterval_mono

lemma realCell_subset_iff (n : ℕ) (l : QuiltLabel n) (a b : List Bool) :
    realQuiltCell n l ⊆ bitInterval a ×ˢ bitInterval b ↔
      a <+: (bitCell n l).1 ∧ b <+: (bitCell n l).2 := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := bitInterval_nonempty (bitCell n l).1
    obtain ⟨y,hy⟩ := bitInterval_nonempty (bitCell n l).2
    exact ⟨bitInterval_subset_iff.mp (fun u hu=>(h (show (u,y)∈realQuiltCell n l from ⟨hu,hy⟩)).1),
      bitInterval_subset_iff.mp (fun v hv=>(h (show (x,v)∈realQuiltCell n l from ⟨hx,hv⟩)).2)⟩
  · rintro ⟨ha,hb⟩ x hx
    exact ⟨bitInterval_mono ha hx.1,bitInterval_mono hb hx.2⟩

theorem realQuilt_box_exact (n : ℕ) (a b : List Bool) :
    (∑l : {l : QuiltLabel n // realQuiltCell n l ⊆ bitInterval a ×ˢ bitInterval b},
      volume (realQuiltCell n l.val)) = ENNReal.ofReal (boxMass n a b) := by
  let A := {l : QuiltLabel n // realQuiltCell n l ⊆ bitInterval a ×ˢ bitInterval b}
  let B := {l : QuiltLabel n // boxLabelTest n a b l=true}
  let e : A ≃ B :=
    { toFun := fun l=>⟨l.val,decide_eq_true ((realCell_subset_iff n l.val a b).mp l.property)⟩
      invFun := fun l=>⟨l.val,(realCell_subset_iff n l.val a b).mpr (of_decide_eq_true l.property)⟩
      left_inv := by intro l; rfl
      right_inv := by intro l; rfl }
  change (∑l:A,volume (realQuiltCell n l.val))=_
  simp only [realQuiltCell_area,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Fintype.card_congr e,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  change (Fintype.card B:ℝ)*(2:ℝ)⁻¹^remainingDepth n =
    (Fintype.card B:ℝ)/Fintype.card (QuiltLabel n)
  rw [quiltLabel_card,Nat.cast_pow,Nat.cast_ofNat,inv_pow,div_eq_mul_inv]

/-- Actual finite Lebesgue measure box packing with constant one. -/
theorem realQuilt_box_packing (n : ℕ) (a b : List Bool) :
    (∑l : {l : QuiltLabel n // realQuiltCell n l ⊆ bitInterval a ×ˢ bitInterval b},
      volume (realQuiltCell n l.val)) ≤ volume (bitInterval a ×ˢ bitInterval b) := by
  rw [realQuilt_box_exact,cellArea]
  exact ENNReal.ofReal_le_ofReal (boxMass_le n a b)

def bitLength (a : List Bool) : ℝ := (2:ℝ)⁻¹^a.length
def bitCenter (a : List Bool) : ℝ := ((bitsCode a:ℝ)+1/2)/2^a.length

lemma bitLength_pos (a : List Bool) : 0<bitLength a := by unfold bitLength; positivity
lemma bitLength_le_one (a : List Bool) : bitLength a≤1 := by unfold bitLength; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma bitInterval_center (a : List Bool) :
    bitInterval a = Ico (bitCenter a-bitLength a/2) (bitCenter a+bitLength a/2) := by
  simp only [bitInterval,bitCenter,bitLength,inv_pow]
  congr 1 <;> field_simp <;> ring

lemma bitCenter_in (a : List Bool) : bitCenter a∈Ioo 0 1 := by
  constructor
  · unfold bitCenter; positivity
  · unfold bitCenter
    apply (div_lt_iff₀ (by positivity)).mpr
    have h : (bitsCode a:ℝ)+1≤2^a.length := by exact_mod_cast bitsCode_lt a
    linarith

lemma bitCenter_sep_of_equal_depth {a b : List Bool} (h : a.length=b.length) (hne : a≠b) :
    bitLength a ≤ |bitCenter a-bitCenter b| := by
  have hc : bitsCode a≠bitsCode b:=fun he=>hne (bitsCode_injective_length a b h he)
  unfold bitCenter bitLength
  rw [h,inv_pow,←sub_div,show (bitsCode a:ℝ)+1/2-(bitsCode b+1/2)=bitsCode a-bitsCode b by ring,
    abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^b.length)]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [inv_mul_cancel₀ (by positivity)]
  rcases lt_or_gt_of_ne hc with hh|hh
  · have hh' : (bitsCode a:ℝ)+1≤bitsCode b := by exact_mod_cast hh
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hh' : (bitsCode b:ℝ)+1≤bitsCode a := by exact_mod_cast hh
    rw [abs_of_nonneg (by linarith)]; linarith

end
end R466.CD
