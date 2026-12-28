module
public import R552.ActualUniformHeight
public import R552.ActualRootPotentialReduction
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothDomain_uniform_centers {n : ℕ} (p : StrictExponent) (j : Fin (n+1)) :
    toothCenter p j.val=Real.pi+(j.val:ℝ)*uniformPeriod (p:ℝ) := by unfold toothCenter uniformPeriod; ring

theorem actual_toothPeriod_eq {n : ℕ} (p : StrictExponent) :
    toothPeriod n p=Real.pi*((n:ℝ)*p+2) := by unfold toothPeriod toothSlope; ring

/-- For the common vertical strip the equally spaced tooth centres within one
period match exactly; teeth in other periods cannot meet this strip. -/
theorem actual_uniform_domain_strip_eq {n : ℕ} (p : StrictExponent) {w : ℂ}
    (hw0 : max 0 (uniformOffset (p:ℝ))≤w.re)
    (hwT : w.re≤min (toothPeriod n p) (uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ))) :
    w∈actualToothDomain n p ↔ w∈uniformToothDomain (p:ℝ) := by
  have hp : 1<(p:ℝ) := p.2
  have hP : 0<uniformPeriod (p:ℝ) := by unfold uniformPeriod; positivity
  have hT : 0<toothPeriod n p := toothPeriod_pos n p
  have hπ := Real.pi_pos
  have h0 : 0≤w.re := (le_max_left _ _).trans hw0
  have hW : w.re≤toothPeriod n p := hwT.trans (min_le_left _ _)
  have hU0 : uniformOffset (p:ℝ)≤w.re := (le_max_right _ _).trans hw0
  have hU1 : w.re≤uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ) := hwT.trans (min_le_right _ _)
  constructor
  · intro h k hk
    have hk0 : 0≤k := by
      by_contra! hneg
      have hkn : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
      have habs := abs_lt.mp hk.1
      have hc : Real.pi+(k:ℝ)*uniformPeriod (p:ℝ)≤uniformOffset (p:ℝ)-Real.pi/2 := by
        unfold uniformPeriod uniformOffset at *
        nlinarith [mul_le_mul_of_nonneg_right hkn (show 0≤Real.pi*(p:ℝ) by positivity),
          mul_pos hπ (sub_pos.mpr hp)]
      linarith
    have hk1 : k≤n := by
      by_contra! hneg
      have hkn : (n+1:ℝ)≤k := by exact_mod_cast (show (n:ℤ)+1≤k by omega)
      have habs := abs_lt.mp hk.1
      have hc : uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ)+Real.pi/2≤
          Real.pi+(k:ℝ)*uniformPeriod (p:ℝ) := by
        unfold uniformPeriod uniformOffset at *
        nlinarith [mul_le_mul_of_nonneg_right hkn (show 0≤Real.pi*(p:ℝ) by positivity),
          mul_pos hπ (sub_pos.mpr hp)]
      linarith
    let j : Fin (n+1) := ⟨k.toNat,by omega⟩
    have hj : (j.val:ℝ)=k := by change (k.toNat:ℝ)=k; exact_mod_cast Int.toNat_of_nonneg hk0
    apply h j 0
    rw [actual_toothDomain_uniform_centers, hj,Int.cast_zero,zero_mul,add_zero]
    exact hk
  · intro h j k hk
    have hj0 : 0≤(j.val:ℝ) := by positivity
    have hj1 : (j.val:ℝ)≤n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    have hk0 : k=0 := by
      rcases lt_trichotomy k 0 with hneg|he|hpos
      · have hkn : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
        have habs := abs_lt.mp hk.1
        -- The actual last centre minus one period is exactly -π.
        have hc : toothCenter p j.val+(k:ℝ)*toothPeriod n p≤ -Real.pi := by
          unfold toothCenter
          rw [actual_toothPeriod_eq]
          have hm := mul_le_mul_of_nonneg_right hkn (show 0≤Real.pi*((n:ℝ)*p+2) by positivity)
          have hm' := mul_le_mul_of_nonneg_left hj1 (show 0≤Real.pi*(p:ℝ) by positivity)
          nlinarith
        linarith
      · exact he
      · have hkp : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
        have habs := abs_lt.mp hk.1
        have hc : toothPeriod n p+Real.pi≤toothCenter p j.val+(k:ℝ)*toothPeriod n p := by
          unfold toothCenter
          nlinarith [mul_le_mul_of_nonneg_right hkp hT.le,show 0≤Real.pi*(p:ℝ)*j.val by positivity]
        linarith
    subst k
    apply h (j.val:ℤ)
    simpa [actual_toothDomain_uniform_centers] using hk

theorem actual_uniform_domain_large {n : ℕ} (p : StrictExponent) (hp : 2≤(p:ℝ)) {w : ℂ}
    (hw0 : 0≤w.re) (hwT : w.re≤toothPeriod n p) (hw : w∈actualToothDomain n p) :
    w∈uniformToothDomain (p:ℝ) := by
  apply (actual_uniform_domain_strip_eq p ?_ ?_).mp hw
  · have h : uniformOffset (p:ℝ)≤0 := by unfold uniformOffset; nlinarith [Real.pi_pos]
    exact max_le hw0 (h.trans hw0)
  · apply le_min hwT
    have he : uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ)=toothPeriod n p-uniformOffset (p:ℝ) := by
      unfold uniformOffset uniformPeriod; rw [actual_toothPeriod_eq]; ring
    rw [he]
    have h : uniformOffset (p:ℝ)≤0 := by unfold uniformOffset; nlinarith [Real.pi_pos]
    linarith

theorem actual_uniform_domain_small {n : ℕ} (p : StrictExponent) (hp : (p:ℝ)≤2) {w : ℂ}
    (hw0 : uniformOffset (p:ℝ)≤w.re)
    (hwT : w.re≤uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ))
    (hw : w∈uniformToothDomain (p:ℝ)) : w∈actualToothDomain n p := by
  apply (actual_uniform_domain_strip_eq p ?_ ?_).mpr hw
  · have h : 0≤uniformOffset (p:ℝ) := by unfold uniformOffset; nlinarith [Real.pi_pos]
    exact max_le (h.trans hw0) hw0
  · apply le_min _ hwT
    have he : uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ)=toothPeriod n p-uniformOffset (p:ℝ) := by
      unfold uniformOffset uniformPeriod; rw [actual_toothPeriod_eq]; ring
    rw [he] at hwT
    have h : 0≤uniformOffset (p:ℝ) := by unfold uniformOffset; nlinarith [Real.pi_pos]
    linarith

end R552
