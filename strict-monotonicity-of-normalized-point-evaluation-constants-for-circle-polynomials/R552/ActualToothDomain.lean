module
public import R552.ActualToothMapOpen
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def closedTooth (c : ℝ) : Set ℂ :=
  {z | |z.re-c|<Real.pi/2 ∧ z.im≤Real.log (Real.cos (z.re-c))}

def toothBelow (c : ℝ) : Set ℂ :=
  {z | |z.re-c|<Real.pi/2 ∧ z.im<Real.log (Real.cos (z.re-c))}

def actualToothDomain (n : ℕ) (p : StrictExponent) : Set ℂ :=
  {z | ∀ j : Fin (n+1), ∀ k : ℤ, z∉closedTooth (toothCenter p j.val+(k:ℝ)*toothPeriod n p)}

theorem actual_closedTooth_eq (c : ℝ) :
    closedTooth c={z | |z.re-c|≤Real.pi/2 ∧ Real.exp z.im≤Real.cos (z.re-c)} := by
  ext z
  change (|z.re-c|<Real.pi/2 ∧ z.im≤Real.log (Real.cos (z.re-c))) ↔ _
  constructor
  · rintro ⟨ha,hb⟩
    have hcos : 0<Real.cos (z.re-c) := Real.cos_pos_of_mem_Ioo (by
      have h := abs_lt.mp ha
      constructor <;> linarith)
    exact ⟨ha.le,(Real.le_log_iff_exp_le hcos).mp hb⟩
  · rintro ⟨ha,hb⟩
    have hp : 0<Real.cos (z.re-c) := (Real.exp_pos _).trans_le hb
    have ha' : |z.re-c|<Real.pi/2 := by
      apply lt_of_le_of_ne ha
      intro h
      rcases eq_or_ne (z.re-c) (Real.pi/2) with he|he
      · rw [he,Real.cos_pi_div_two] at hp; linarith
      · have hneg : z.re-c= -Real.pi/2 := by
          rcases le_total 0 (z.re-c) with h₁|h₁
          · rw [abs_of_nonneg h₁] at h; exact False.elim (he h)
          · rw [abs_of_nonpos h₁] at h; linarith
        rw [hneg,neg_div,Real.cos_neg,Real.cos_pi_div_two] at hp
        linarith
    exact ⟨ha',(Real.le_log_iff_exp_le hp).mpr hb⟩

theorem actual_closedTooth_closed (c : ℝ) : IsClosed (closedTooth c) := by
  rw [actual_closedTooth_eq]
  exact (isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isClosed_le (Real.continuous_exp.comp Complex.continuous_im)
      (Real.continuous_cos.comp (Complex.continuous_re.sub continuous_const)))

theorem actual_toothBelow_open (c : ℝ) : IsOpen (toothBelow c) := by
  have he : toothBelow c={z | |z.re-c|<Real.pi/2 ∧ Real.exp z.im<Real.cos (z.re-c)} := by
    ext z
    change (|z.re-c|<Real.pi/2 ∧ z.im<Real.log (Real.cos (z.re-c))) ↔ _
    constructor
    · rintro ⟨ha,hb⟩
      have hcos : 0<Real.cos (z.re-c) := Real.cos_pos_of_mem_Ioo (by
        have h := abs_lt.mp ha
        constructor <;> linarith)
      exact ⟨ha,(Real.lt_log_iff_exp_lt hcos).mp hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨ha,(Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hb)).mpr hb⟩
  rw [he]
  exact (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (Real.continuous_exp.comp Complex.continuous_im)
      (Real.continuous_cos.comp (Complex.continuous_re.sub continuous_const)))

theorem actual_tooth_not_above {c : ℝ} {z : ℂ} (hz : z∈closedTooth c) : z.im≤0 := by
  rw [actual_closedTooth_eq] at hz
  have h : Real.exp z.im≤1 := hz.2.trans (Real.cos_le_one _)
  exact Real.exp_le_one_iff.mp h

theorem actual_toothDomain_above {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : 0<z.im) :
    z∈actualToothDomain n p := by
  intro j k h
  exact (not_le_of_gt hz) (actual_tooth_not_above h)

theorem actual_toothDomain_upward {n : ℕ} (p : StrictExponent) {z w : ℂ} (hz : z∈actualToothDomain n p)
    (hre : w.re=z.re) (him : z.im≤w.im) : w∈actualToothDomain n p := by
  intro j k hw
  exact hz j k ⟨by simpa [hre] using hw.1,him.trans (by simpa [hre] using hw.2)⟩

theorem actualToothMap_image_preconnected {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    IsPreconnected (actualToothMap n p '' upperHalfPlane) :=
  actual_upperHalfPlane_convex.isPreconnected.image _ (fun z hz => (actualToothMap_derivative hn p hz).continuousAt.continuousWithinAt)

theorem actualToothMap_image_has_high_point {n : ℕ} (p : StrictExponent) :
    ∃ w∈actualToothMap n p '' upperHalfPlane,0<w.im := by
  obtain ⟨Y,K,h⟩ := actual_toothHeight_upper_control (n:=n) p
  let y := max Y (|K|/toothSlope n p)+1
  have hY : Y<y := by have H := le_max_left Y (|K|/toothSlope n p); dsimp [y]; linarith
  let z := (y:ℂ)*Complex.I
  have hz : z.im=y := by simp [z,Complex.mul_im]
  obtain ⟨hpos,hbound⟩ := h z (hz.symm ▸ hY)
  refine ⟨actualToothMap n p z,⟨z,hpos,rfl⟩,?_⟩
  have h' : |K|/toothSlope n p<z.im := by
    rw [hz]; have H := le_max_right Y (|K|/toothSlope n p); dsimp [y]; linarith
  have h'' := (div_lt_iff₀ (toothSlope_pos n p)).mp h'
  have hb := (abs_le.mp hbound).1
  nlinarith [le_abs_self K]

theorem actualToothMap_image_subset_domain {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    actualToothMap n p '' upperHalfPlane⊆actualToothDomain n p := by
  intro z hz j k
  let c := toothCenter p j.val+(k:ℝ)*toothPeriod n p
  have hdis : Disjoint (closedTooth c)ᶜ (toothBelow c) := by
    rw [Set.disjoint_left]
    intro w hw ht
    exact hw ⟨ht.1,ht.2.le⟩
  have hsubset : actualToothMap n p '' upperHalfPlane⊆(closedTooth c)ᶜ ∪ toothBelow c := by
    intro w hw
    by_cases H : w∈closedTooth c
    · right
      refine ⟨H.1,lt_of_le_of_ne H.2 ?_⟩
      intro he
      exact Set.disjoint_left.mp (actualToothMap_avoids_all_arcs hn p j k) hw ⟨H.1,he⟩
    · exact Or.inl H
  obtain ⟨w,hw,hwpos⟩ := actualToothMap_image_has_high_point (n:=n) p
  exact (actualToothMap_image_preconnected hn p).subset_left_of_subset_union
    (actual_closedTooth_closed c).isOpen_compl (actual_toothBelow_open c) hdis hsubset
    ⟨w,hw,fun h => (not_le_of_gt hwpos) (actual_tooth_not_above h)⟩ hz
end R552
