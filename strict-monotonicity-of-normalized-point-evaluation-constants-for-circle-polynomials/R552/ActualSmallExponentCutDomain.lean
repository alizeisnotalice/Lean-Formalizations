module
public import R552.ActualSmallExponentCutGeometry
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem capacityCut_left_half_tooth {n : ℕ} (p : StrictExponent) {w : ℂ}
    (h0 : 0≤w.re) (h1 : w.re≤Real.pi) :
    w∈actualToothDomain n p ↔ w∉closedTooth Real.pi := by
  have hp : 1<(p:ℝ) := p.2
  have hT := toothPeriod_pos n p
  constructor
  · intro h
    have H := h 0 0
    simpa [toothCenter] using H
  · intro h j k hk
    have H := abs_lt.mp hk.1
    have hj0 : 0≤(j.val:ℝ) := by positivity
    have hj1 : (j.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hk0 : k=0 := by
      rcases lt_trichotomy k 0 with Hk|Hk|Hk
      · have hK : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
        have hc : toothCenter p j.val+(k:ℝ)*toothPeriod n p≤ -Real.pi := by
          unfold toothCenter; rw [actual_toothPeriod_eq]
          nlinarith [mul_le_mul_of_nonneg_right hK (show 0≤Real.pi*((n:ℝ)*p+2) by positivity),
            mul_le_mul_of_nonneg_left hj1 (show 0≤Real.pi*(p:ℝ) by positivity)]
        linarith [H.2,Real.pi_pos]
      · exact Hk
      · have hK : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
        have hc : toothCenter p j.val+(k:ℝ)*toothPeriod n p≥toothPeriod n p+Real.pi := by
          unfold toothCenter
          nlinarith [mul_le_mul_of_nonneg_right hK hT.le,show 0≤Real.pi*p*j.val by positivity]
        have ht : 2*Real.pi≤toothPeriod n p := by rw [actual_toothPeriod_eq]; nlinarith [show 0≤Real.pi*n*p by positivity]
        linarith [H.1,Real.pi_pos]
    subst k
    simp only [Int.cast_zero,zero_mul,add_zero] at hk H
    have hj : j=0 := by
      by_contra! hn
      have hJnat : 1≤j.val := by by_contra! h; exact hn (Fin.ext (by change j.val=0; omega))
      have hJ : (1:ℝ)≤j.val := by exact_mod_cast hJnat
      have hc : 2*Real.pi<toothCenter p j.val := by
        unfold toothCenter
        nlinarith [mul_le_mul_of_nonneg_right hJ (show 0≤Real.pi*p by positivity),mul_pos Real.pi_pos (sub_pos.mpr hp)]
      linarith [H.1,Real.pi_pos]
    subst j
    exact h (by simpa [toothCenter] using hk)

theorem capacityCut_uniformTwo_left_half {w : ℂ} (h0 : 0≤w.re) (h1 : w.re≤Real.pi) :
    w∈uniformToothDomain 2 ↔ w∉closedTooth Real.pi := by
  constructor
  · intro h
    simpa using h 0
  · intro h k hk
    have H := abs_lt.mp hk.1
    unfold uniformPeriod at H
    rcases lt_trichotomy k 0 with hK|hK|hK
    · have hc : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
      nlinarith [H.2,mul_le_mul_of_nonneg_right hc (show 0≤Real.pi*2 by positivity),Real.pi_pos]
    · subst k
      exact h (by simpa using hk)
    · have hc : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
      nlinarith [H.1,mul_le_mul_of_nonneg_right hc (show 0≤Real.pi*2 by positivity),Real.pi_pos]

theorem actualToothDomain_mid_reflect_iff {n : ℕ} (p : StrictExponent) (w : ℂ) :
    ((toothPeriod n p:ℝ):ℂ)-conj w∈actualToothDomain n p ↔ w∈actualToothDomain n p := by
  let T := toothPeriod n p
  have hEq (j : Fin (n+1)) (k : ℤ) :
      T-(toothCenter p j.val+(k:ℝ)*T)=toothCenter p j.rev.val+((-k:ℤ):ℝ)*T := by
    unfold T
    rw [actual_toothPeriod_eq]
    unfold toothCenter
    have hJ : (j.rev.val:ℝ)=(n:ℝ)-j.val := by
      rw [Fin.val_rev]
      rw [show n+1-(j.val+1)=n-j.val by omega]
      exact Nat.cast_sub (Nat.le_of_lt_succ j.isLt)
    rw [hJ,Int.cast_neg]; ring
  have hReflect (j : Fin (n+1)) (k : ℤ) :
    (((T:ℝ):ℂ)-conj w)∈closedTooth (toothCenter p j.val+(k:ℝ)*T) ↔
      w∈closedTooth (toothCenter p j.rev.val+((-k:ℤ):ℝ)*T) := by
    rw [←hEq]
    unfold closedTooth
    simp only [mem_setOf_eq,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_sub,neg_neg]
    rw [show T-w.re-(toothCenter p j.val+(k:ℝ)*T)= -(w.re-(T-(toothCenter p j.val+(k:ℝ)*T))) by ring,
      abs_neg,Real.cos_neg]
  constructor
  · intro h j k hk
    have H := h j.rev (-k)
    apply H
    apply (hReflect j.rev (-k)).mpr
    simpa using hk
  · intro h j k hk
    exact h j.rev (-k) ((hReflect j k).mp hk)

theorem uniformTwo_domain_negative_reflect (w : ℂ) :
    -conj w∈uniformToothDomain 2 ↔ w∈uniformToothDomain 2 := by
  have hR (k : ℤ) : (-conj w)∈closedTooth (Real.pi+(k:ℝ)*uniformPeriod 2) ↔
      w∈closedTooth (Real.pi+((-k-1:ℤ):ℝ)*uniformPeriod 2) := by
    have h : Real.pi+((-k-1:ℤ):ℝ)*uniformPeriod 2=-(Real.pi+(k:ℝ)*uniformPeriod 2) := by
      unfold uniformPeriod; push_cast; ring
    rw [h]
    unfold closedTooth
    simp only [mem_setOf_eq,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,neg_neg]
    rw [show -w.re-(Real.pi+(k:ℝ)*uniformPeriod 2)= -(w.re-(-(Real.pi+(k:ℝ)*uniformPeriod 2))) by ring,
      abs_neg,Real.cos_neg]
  constructor
  · intro h k hk
    apply h (-k-1)
    apply (hR (-k-1)).mpr
    simpa [show -(-k-1)-1=k by omega] using hk
  · intro h k hk
    exact h (-k-1) ((hR k).mp hk)

theorem capacityCut_domain_iff {n : ℕ} (p : StrictExponent) (hp : (p:ℝ)≤2) (i : CapacityCutIndex n) {w : ℂ}
    (hl : capacityCutL p i≤w.re) (hr : w.re≤capacityCutR p i) :
    w∈actualToothDomain n p ↔ w-(capacityCutShift p i:ℝ)∈uniformToothDomain (capacityCutQ p i) := by
  have hp0 : 0<(p:ℝ) := by linarith [p.2]
  rcases i with k|k
  · simp only [capacityCutL,capacityCutR] at hl hr
    simp only [capacityCutShift,capacityCutQ,Complex.ofReal_zero,sub_zero]
    have h0 : 0≤w.re := by linarith [Real.pi_pos, show 0≤(k.val:ℝ)*uniformPeriod (p:ℝ) by unfold uniformPeriod; positivity]
    have hT : w.re≤toothPeriod n p := hr.trans (capacityCut_left_right_bounds p (.inl k)).2.2
    have hOff : uniformOffset (p:ℝ)≤Real.pi := by unfold uniformOffset; nlinarith [show 0≤Real.pi*p by positivity]
    have hL : uniformOffset (p:ℝ)≤w.re := by linarith [show 0≤(k.val:ℝ)*uniformPeriod (p:ℝ) by unfold uniformPeriod; positivity]
    have hR : w.re≤uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ) := by
      have hk : (k.val:ℝ)+1≤n := by exact_mod_cast k.isLt
      unfold uniformOffset uniformPeriod at *
      nlinarith [mul_le_mul_of_nonneg_right hk (show 0≤Real.pi*p by positivity),mul_pos Real.pi_pos (show 0<(p:ℝ) by linarith [p.2])]
    exact actual_uniform_domain_strip_eq p (max_le h0 hL) (le_min hT hR)
  · cases k
    · simp only [capacityCutL,capacityCutR] at hl hr
      simp only [capacityCutShift,capacityCutQ,Complex.ofReal_zero,sub_zero]
      exact (capacityCut_left_half_tooth p hl hr).trans (capacityCut_uniformTwo_left_half hl hr).symm
    · let v := ((toothPeriod n p:ℝ):ℂ)-conj w
      simp only [capacityCutL,capacityCutR] at hl hr
      have h0 : 0≤v.re := by unfold v; simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re]; linarith
      have h1 : v.re≤Real.pi := by unfold v; simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re]; linarith
      have he : v= -conj (w-(toothPeriod n p:ℝ)) := by unfold v; simp
      simp only [capacityCutShift,capacityCutQ]
      rw [←actualToothDomain_mid_reflect_iff p w,←uniformTwo_domain_negative_reflect (w-(toothPeriod n p:ℝ)),←he]
      exact (capacityCut_left_half_tooth p h0 h1).trans (capacityCut_uniformTwo_left_half h0 h1).symm

theorem capacityCutPhysical_domain {n : ℕ} (p : StrictExponent) (hp : (p:ℝ)≤2) (i : CapacityCutIndex n)
    {z : ℂ} (hz : z∈upperHalfPlane) (hx : z.re∈Icc (capacityCutA i) (capacityCutB i)) :
    capacityCutPhysical p i z∈actualToothDomain n p := by
  have hr := capacityCut_physical_range p i hz hx
  apply (capacityCut_domain_iff p hp i hr.1 hr.2).mpr
  unfold capacityCutPhysical
  rw [add_sub_cancel_right]
  exact actual_uniformMap_image_subset_domain (capacityCutQ_gt_one p i) ⟨z,hz,rfl⟩

end R552
