module
public import R552.ActualToothBoundaryDerivative
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothBoundaryAngle_derivative_pos {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (j : Fin (n+1)) (ht : t∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ)) :
    0<deriv (toothBoundaryAngle n p) t := by
  have hgap := actual_toothGap_between_nodes p j ht
  rw [(actual_toothBoundaryAngle_derivative hn p hgap j ht).deriv,Complex.inv_re]
  have hB := actual_toothGap_boundary_re_pos p hgap
  have hB0 : toothBoundaryValue n p (periodicExp t)≠0 := by intro h; rw [h,Complex.zero_re] at hB; linarith
  exact div_pos hB (Complex.normSq_pos.mpr hB0)

theorem actual_toothBoundaryAngle_strictMono {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) :
    StrictMonoOn (toothBoundaryAngle n p) (Ioo (toothNode n p j.castSucc) (toothNode n p j.succ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact (actual_toothBoundaryAngle_continuousOn p).mono (fun t ht => actual_toothGap_between_nodes p j ht)
  · intro t ht
    exact actual_toothBoundaryAngle_derivative_pos hn p j (interior_subset ht)

theorem actual_toothGap_unique_node {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    ∃! j : Fin (n+1), t∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ) := by
  let F := toothNode n p
  have hnot (i : Fin (n+2)) : F i≠t := by
    intro h
    have H := actual_toothNode_root p i
    change periodicExp (F i:ℂ)=1 ∨ periodicExp (F i:ℂ)∈(extremalPolynomial n p).roots at H
    rw [h] at H
    rcases H with h1|h1
    · exact periodicExp_real_ne_one ht.1 ht.2.1 h1
    · exact ht.2.2 ((Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp h1)
  let S := (Finset.univ : Finset (Fin (n+2))).filter (fun i => F i<t)
  have hS : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [show F 0=0 from actual_toothNode_zero n p]; exact ht.1⟩⟩
  let i := S.max' hS
  have hi : F i<t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hlast : i.val<n+1 := by
    by_contra! h
    have he : i=Fin.last (n+1) := Fin.ext (by have H := i.isLt; simp; omega)
    rw [he,show F (Fin.last (n+1))=2*Real.pi from actual_toothNode_last n p] at hi
    linarith [ht.2.1]
  let j : Fin (n+1) := ⟨i.val,hlast⟩
  have hcast : j.castSucc=i := Fin.ext rfl
  have hnext : t<F j.succ := by
    by_contra! h
    have hlt : F j.succ<t := lt_of_le_of_ne h (hnot _)
    have hmem : j.succ∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
    have H := Finset.le_max' S _ hmem
    change j.val+1 ≤ i.val at H
    have he : j.val=i.val := rfl
    omega
  refine ⟨j,⟨by rw [hcast]; exact hi,hnext⟩,?_⟩
  intro k hk
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with H|H
  · have hle : k.succ≤j.castSucc := by change k.val+1≤j.val; omega
    have hh := F.monotone hle
    have H1 : F k.succ≤F j.castSucc := hh
    change F k.castSucc<t ∧ t<F k.succ at hk
    rw [hcast] at H1
    linarith
  · have hle : j.succ≤k.castSucc := by change j.val+1≤k.val; omega
    have hh := F.monotone hle
    change F k.castSucc<t ∧ t<F k.succ at hk
    linarith

theorem actual_toothCenter_separation {n : ℕ} (p : StrictExponent) (j l : Fin (n+1)) (k m : ℤ)
    (h : j≠l ∨ k≠m) :
    Real.pi < |(toothCenter p j.val+(k:ℝ)*toothPeriod n p)-(toothCenter p l.val+(m:ℝ)*toothPeriod n p)| := by
  have hp : 1<(p:ℝ) := p.2
  have hπ := Real.pi_pos
  have hsep : Real.pi<Real.pi*p := by nlinarith
  have hj : (j.val:ℝ)≤n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have hl : (l.val:ℝ)≤n := by exact_mod_cast (Nat.le_of_lt_succ l.isLt)
  have hnj : 0≤(j.val:ℝ) := by positivity
  have hnl : 0≤(l.val:ℝ) := by positivity
  let T := toothPeriod n p
  have hT : 0<T := toothPeriod_pos n p
  rcases lt_trichotomy k m with H|H|H
  · have H' : (k:ℝ)+1≤m := by exact_mod_cast (show k+1≤m by omega)
    have hm := mul_le_mul_of_nonneg_right H' hT.le
    change Real.pi < |toothCenter p j.val+(k:ℝ)*T-(toothCenter p l.val+(m:ℝ)*T)|
    have hf : toothCenter p l.val+(m:ℝ)*T-(toothCenter p j.val+(k:ℝ)*T)≥2*Real.pi := by
      unfold toothCenter T toothPeriod toothSlope at *
      nlinarith [mul_le_mul_of_nonneg_left hj (show 0≤Real.pi*p by positivity),
        mul_nonneg hnl (show 0≤Real.pi*p by positivity)]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · subst m
    have hne : j≠l := h.resolve_right (not_not_intro rfl)
    have hne' : j.val≠l.val := fun H => hne (Fin.ext H)
    have he : toothCenter p j.val+(k:ℝ)*T-(toothCenter p l.val+(k:ℝ)*T)=Real.pi*p*((j.val:ℝ)-(l.val:ℝ)) := by
      unfold toothCenter; ring
    rw [he,abs_mul,abs_of_pos (mul_pos hπ (by linarith))]
    have hn : 1≤|(j.val:ℝ)-(l.val:ℝ)| := by
      rcases lt_or_gt_of_ne hne' with H|H
      · have H' : (j.val:ℝ)+1≤l.val := by exact_mod_cast (show j.val+1≤l.val by omega)
        rw [abs_of_nonpos (by linarith)]; linarith
      · have H' : (l.val:ℝ)+1≤j.val := by exact_mod_cast (show l.val+1≤j.val by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0≤Real.pi*p by positivity)]
  · have H' : (m:ℝ)+1≤k := by exact_mod_cast (show m+1≤k by omega)
    have hm := mul_le_mul_of_nonneg_right H' hT.le
    change Real.pi < |toothCenter p j.val+(k:ℝ)*T-(toothCenter p l.val+(m:ℝ)*T)|
    have hf : toothCenter p j.val+(k:ℝ)*T-(toothCenter p l.val+(m:ℝ)*T)≥2*Real.pi := by
      unfold toothCenter T toothPeriod toothSlope at *
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0≤Real.pi*p by positivity),
        mul_nonneg hnj (show 0≤Real.pi*p by positivity)]
    rw [abs_of_nonneg (by linarith)]
    linarith
end R552
