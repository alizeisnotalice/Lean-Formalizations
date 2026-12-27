module

public import Gilbert.Gram
public import Gilbert.LocalFamily
public import Gilbert.Network
public import Gilbert.FlowMin

/-! ## Gilbert.Projection -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GS

/-- Concavity tangent at k, including k=1 and 0<q≤1. -/
lemma pow_increment {k q : ℝ} (hk : 1 ≤ k) (hq : 0<q) (hq' : q≤1) :
    q*k^(q-1) ≤ k^q - (k-1)^q := by
  have hkp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hdiv : 1/k ≤ 1 := (div_le_one hkp).mpr hk
  have h := rpow_one_add_le_one_add_mul_self (s := -(1/k)) (by linarith) hq.le hq'
  have he : k-1 = k*(1+ -(1/k)) := by field_simp <;> ring
  have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hkp.le q)
  rw [he, Real.mul_rpow hkp.le (by linarith),Real.rpow_sub_one hkp.ne']
  linarith only [hm, show k^q*(1+q * -(1/k)) = k^q-q*(k^q/k) by ring]

/-- Sharp weak-to-strong sum bound for finite positive projection lists. Instead
of sorting, peel a minimizing entry and charge it to a concavity increment. -/
theorem exceedance_to_square {ι : Type*} (s : Finset ι) (x : ι → ℝ) {p A : ℝ}
    (hp : 1/2 < p) (hp' : p < 1)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (weak : ∀ t ⊆ s, ∀ i ∈ t, (∀ j ∈ t, x i ≤ x j) → x i ≤ A*(t.card:ℝ)^(p-1)) :
    ∑ i ∈ s, x i^2 ≤ A^2/(2*p-1) * (s.card:ℝ)^(2*p-1) := by
  classical
  let q := 2*p-1
  have hq : 0<q := by dsimp [q]; linarith
  have hq' : q≤1 := by dsimp [q]; linarith
  change _ ≤ A^2/q*(s.card:ℝ)^q
  induction' s using Finset.strongInductionOn with s ih
  by_cases h : s.Nonempty
  · obtain ⟨i,hi,hm⟩ := s.exists_min_image x h
    have wi := weak s (Finset.Subset.refl s) i hi hm
    have wi2 := mul_self_le_mul_self (hx i hi) wi
    have equality : (s.card:ℝ)^(p-1)*(s.card:ℝ)^(p-1) = (s.card:ℝ)^(q-1) := by
      rw [← Real.rpow_add (by exact_mod_cast (Finset.card_pos.mpr h) : (0:ℝ)<s.card)]; congr 1; dsimp [q]; ring
    have hi2 : x i^2 ≤ A^2 * (s.card:ℝ)^(q-1) := by
      rw [← equality]; simpa [sq,mul_mul_mul_comm] using wi2
    have herase := ih (s.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hx _ (Finset.mem_of_mem_erase hj))
      (fun t ht => weak t (ht.trans (Finset.erase_subset _ _)))
    have hc : ((s.erase i).card:ℝ) = (s.card:ℝ)-1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.one_le_card.mpr h)]; norm_num
    rw [hc] at herase
    have inc := pow_increment (k := s.card) (q := q) (by exact_mod_cast Finset.one_le_card.mpr h) hq hq'
    have hpos : 0 ≤ A^2/q := by positivity
    have step := mul_le_mul_of_nonneg_left inc hpos
    have cancel : (A^2/q)*q = A^2 := div_mul_cancel₀ _ hq.ne'
    rw [← Finset.add_sum_erase _ _ hi]
    nlinarith [show A^2/q*(q*(s.card:ℝ)^(q-1)) = A^2*(s.card:ℝ)^(q-1) by rw [← mul_assoc,cancel]]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h,Real.zero_rpow hq.ne']

end GS

end
end

/-! ## Gilbert.Blocks -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d : ℕ} {ι : Type*}

/-- Select a same-scale family and its nonnegative projections. m∈[l,2l] and
the all-subset vector inequality force each positive order statistic at rank k
to be at most 2^p k^(p−1). -/
lemma projection_min_bound (s : Finset ι) (m : ι → ℝ) (e : ι → Space d)
    (v : Space d) (hv : ‖v‖=1) {p l : ℝ} (hp : 0<p) (hl : 0<l)
    (mass : ∀ i ∈ s, l ≤ m i ∧ m i ≤ 2*l)
    (local_test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p)
    {t : Finset ι} (ht : t ⊆ s) {i : ι} (hi : i ∈ t)
    (hx : 0 ≤ ⟪e i,v⟫) (hmin : ∀ j ∈ t, ⟪e i,v⟫ ≤ ⟪e j,v⟫) :
    ⟪e i,v⟫ ≤ (2:ℝ)^p*(t.card:ℝ)^(p-1) := by
  classical
  have hkN : 0<t.card := Finset.card_pos.mpr ⟨i,hi⟩
  have hk : 0<(t.card:ℝ) := by exact_mod_cast hkN
  have hlo : 0 < l^p := Real.rpow_pos_of_pos hl _
  have hsum : ∑ j ∈ t, m j ≤ (t.card:ℝ)*(2*l) := by
    simpa using t.sum_le_card_nsmul m (2*l) (fun j hj => (mass j (ht hj)).2)
  have hgood : 0 ≤ ∑ j ∈ t, m j := Finset.sum_nonneg (fun j hj => hl.le.trans (mass j (ht hj)).1)
  have hh : (t.card:ℝ)*(l^p * ⟪e i,v⟫) ≤ (t.card:ℝ)^p * ((2:ℝ)^p*l^p) := calc
    _ = ∑ _j ∈ t, (l^p * ⟪e i,v⟫) := by simp
    _ ≤ ∑ j ∈ t, m j^p * ⟪e j,v⟫ := by
      apply Finset.sum_le_sum; intro j hj
      exact mul_le_mul (Real.rpow_le_rpow hl.le (mass j (ht hj)).1 hp.le) (hmin j hj) hx
        (Real.rpow_nonneg (hl.le.trans (mass j (ht hj)).1) _)
    _ = ⟪∑ j ∈ t, m j ^ p • e j,v⟫ := by rw [sum_inner]; simp only [real_inner_smul_left]
    _ ≤ ‖∑ j ∈ t, m j^p • e j‖ := by simpa [hv] using real_inner_le_norm (∑ j ∈ t, m j^p • e j) v
    _ ≤ (∑ j ∈ t, m j)^p := local_test t ht
    _ ≤ _ := by
      convert Real.rpow_le_rpow hgood hsum hp.le using 1
      rw [Real.mul_rpow hk.le (by positivity : (0:ℝ)≤2*l), Real.mul_rpow (by norm_num : (0:ℝ)≤2) hl.le]
  rw [Real.rpow_sub_one hk.ne', ← mul_div_assoc]
  apply (le_div_iff₀ hk).mpr
  apply (mul_le_mul_iff_of_pos_right hlo).mp
  convert hh using 1 <;> ring

theorem shell_squared_projection (s : Finset ι) (m : ι → ℝ) (e : ι → Space d)
    (v : Space d) (hv : ‖v‖=1) {p l : ℝ} (hp : 1/2<p) (hp' : p<1) (hl : 0<l)
    (mass : ∀ i ∈ s, l ≤ m i ∧ m i ≤ 2*l)
    (local_test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p) :
    ∑ j ∈ s, ⟪e j,v⟫^2 ≤ 2*((2:ℝ)^p)^2/(2*p-1)*(s.card:ℝ)^(2*p-1) := by
  classical
  let C := ((2:ℝ)^p)^2/(2*p-1)
  have hq : 0<2*p-1 := by linarith
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) hq.le
  have oneSide (t : Finset ι) (ht : t ⊆ s) (w : Space d) (hw : ‖w‖=1) (hx : ∀ j ∈ t, 0≤⟪e j,w⟫) :
      ∑ j ∈ t, ⟪e j,w⟫^2 ≤ C * (s.card:ℝ)^(2*p-1) := by
    apply le_trans (exceedance_to_square t (fun j => ⟪e j,w⟫) hp hp' hx (A:=(2:ℝ)^p) ?_)
    · apply mul_le_mul_of_nonneg_left _ hC
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hq.le
      exact_mod_cast Finset.card_le_card ht
    · intro T hT i hi hmin
      exact projection_min_bound s m e w hw (by linarith) hl mass local_test (hT.trans ht) hi
        (hx i (hT hi)) hmin
  let P := s.filter (fun i => 0 ≤ ⟪e i,v⟫)
  let N := s.filter (fun i => ¬0 ≤ ⟪e i,v⟫)
  have h1 := oneSide P (Finset.filter_subset _ _) v hv (fun j hj => (Finset.mem_filter.mp hj).2)
  have h2 := oneSide N (Finset.filter_subset _ _) (-v) (by simpa using hv)
    (fun j hj => by rw [inner_neg_right]; exact neg_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hj).2))
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 ≤ ⟪e i,v⟫)]
  simp only [inner_neg_right, neg_sq] at h2
  change (∑ i ∈ P, ⟪e i,v⟫^2) + (∑ i ∈ N, ⟪e i,v⟫^2) ≤ _
  calc
    _ ≤ C*(s.card:ℝ)^(2*p-1)+C*(s.card:ℝ)^(2*p-1) := add_le_add h1 h2
    _ = _ := by dsimp only [C]; ring
end GS

end
end

/-! ## Gilbert.BlockSum -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GS
variable {d : ℕ} {ι : Type*}
theorem shell_vector_sum (s : Finset ι) (m : ι → ℝ) (e : ι → Space d)
    {p l : ℝ} (hp : 0<p) (hl : 0<l) (mass : ∀ i ∈ s, l ≤ m i ∧ m i ≤ 2*l)
    (local_test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p) :
    ‖∑ j ∈ s, e j‖ ≤ (2:ℝ)^p*(s.card:ℝ)^p := by
  classical
  let U := ∑ j ∈ s, e j
  let P := s.filter (fun i => 0 ≤ ⟪e i,U⟫)
  let M := (2:ℝ)^p*(s.card:ℝ)^p
  have ht : P ⊆ s := Finset.filter_subset _ _
  have inc : ‖U‖^2 ≤ ∑ i ∈ P, ⟪e i,U⟫ := calc
    ‖U‖^2 = ∑ i ∈ s, ⟪e i,U⟫ := by rw [←sum_inner]; exact (real_inner_self_eq_norm_sq U).symm
    _ ≤ _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum; intro i _; split_ifs with h
      · rfl
      · exact (lt_of_not_ge h).le
  have hm : ∑ j ∈ P, m j ≤ (s.card:ℝ)*(2*l) := calc
    _ ≤ (P.card:ℝ)*(2*l) := by simpa using P.sum_le_card_nsmul m (2*l) (fun j hj => (mass j (ht hj)).2)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card ht) (by positivity)
  have step : l^p*‖U‖^2 ≤ (l^p*M)*‖U‖ := calc
    _ ≤ l^p*(∑ i ∈ P, ⟪e i,U⟫) := mul_le_mul_of_nonneg_left inc (Real.rpow_nonneg hl.le _)
    _ ≤ ∑ i ∈ P, m i^p*⟪e i,U⟫ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hl.le (mass i (ht hi)).1 hp.le) ((Finset.mem_filter.mp hi).2)
    _ = ⟪∑ i ∈ P, m i^p • e i,U⟫ := by rw [sum_inner]; simp only [real_inner_smul_left]
    _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((local_test P ht).trans (by
      have pow := Real.rpow_le_rpow (Finset.sum_nonneg (fun j hj => hl.le.trans (mass j (ht hj)).1)) hm hp.le
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ 2*l),Real.mul_rpow (by norm_num : (0:ℝ)≤2) hl.le] at pow
      simpa only [M,mul_assoc,mul_left_comm,mul_comm] using pow)) (norm_nonneg _))
  have lp := Real.rpow_pos_of_pos hl p
  change ‖U‖ ≤ M
  by_cases h : ‖U‖ = 0
  · rw [h]; dsimp [M]; positivity
  apply (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).mp
  rw [mul_assoc] at step
  simpa [sq] using (mul_le_mul_iff_of_pos_left lp).mp step
end GS

end
end

/-! ## Gilbert.Class -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d : ℕ} {ι κ : Type*} [DecidableEq κ]

/-- Discard cross-block terms only when the polynomial has the correct sign.
The remaining contribution is the sum of the true within-block Gram and vector-square terms. -/
theorem polynomial_split (s : Finset ι) (types : Finset κ) (key : ι → κ) (maps : ∀ i ∈ s, key i ∈ types)
    (e : ι → Space d) (unit : ∀ i ∈ s, ‖e i‖=1) {ε : ℝ} (hε : 0≤ε)
    (cross : ∀ i ∈ s, ∀ j ∈ s, key i ≠ key j → ⟪e i,e j⟫ ≤ ε) :
    ∑ i ∈ s, ∑ j ∈ s, (⟪e i,e j⟫-ε)*(⟪e i,e j⟫+1) ≤
    ∑ c ∈ types, let T := s.filter (fun i => key i=c)
                 (∑ i ∈ T, ∑ j ∈ T, ⟪e i,e j⟫^2) + ‖∑ i ∈ T, e i‖^2 := by
  classical
  have row (i : ι) (hi : i ∈ s) : ∑ j ∈ s, (⟪e i,e j⟫-ε)*(⟪e i,e j⟫+1) ≤
    ∑ j ∈ s with key j=key i, (⟪e i,e j⟫^2 + ⟪e i,e j⟫) := by
    rw [Finset.sum_filter]; apply Finset.sum_le_sum; intro j hj
    have habs : |⟪e i,e j⟫| ≤ 1 := by
      simpa only [unit i hi, unit j hj, one_mul] using abs_real_inner_le_norm (e i) (e j)
    have low := (abs_le.mp habs).1
    by_cases hc : key j=key i
    · rw [if_pos hc]; nlinarith [mul_nonneg hε (show 0≤⟪e i,e j⟫+1 by linarith)]
    · rw [if_neg hc]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cross _ hi _ hj (Ne.symm hc))) (by linarith)
  apply (Finset.sum_le_sum row).trans
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_le_sum; intro c hc
  let T := s.filter (fun i => key i=c)
  change (∑ i ∈ T, ∑ j ∈ s with key j=key i, _) ≤ (∑ i ∈ T, ∑ j ∈ T, _) + _
  have combine : (∑ i ∈ T, ∑ j ∈ T, (⟪e i,e j⟫^2 + ⟪e i,e j⟫)) =
      (∑ i ∈ T, ∑ j ∈ T, ⟪e i,e j⟫^2) + ‖∑ i ∈ T, e i‖^2 := by
    simp only [Finset.sum_add_distrib, gram_linear_sum]
  rw [←combine]
  apply le_of_eq
  apply Finset.sum_congr rfl; intro i hi; rw [(Finset.mem_filter.mp hi).2]

theorem sum_power_of_card_blocks (s : Finset ι) (types : Finset κ) (key : ι → κ) (maps : ∀ i ∈ s, key i ∈ types)
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ c ∈ types, ((s.filter (fun i => key i=c)).card:ℝ)^p) ≤ (s.card:ℝ)^p := by
  classical
  have helper (t : Finset κ) (z : κ → ℝ) (hz : ∀ i,0≤z i) :
      (∑ c ∈ t, z c^p) ≤ (∑ c ∈ t, z c)^p := by
    induction t using Finset.induction_on with
    | empty => simp [Real.zero_rpow (show p≠0 by linarith)]
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (add_le_add_right ih _).trans (Real.add_rpow_le_rpow_add (hz _) (Finset.sum_nonneg (fun j _ => hz j)) hp)
  have h := helper types (fun c => ((s.filter (fun i => key i=c)).card:ℝ)) (fun _ => Nat.cast_nonneg _)
  have sumcard := Finset.card_eq_sum_card_fiberwise (f:=key) (s:=s) (t:=types) maps
  have hn : (s.card:ℝ) = ∑ c ∈ types, ((s.filter (fun i => key i=c)).card:ℝ) := by exact_mod_cast sumcard
  rwa [←hn] at h
end GS

end
end

/-! ## Gilbert.PairBound -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- Scalar increment paying for the Gram entry of two differently scaled edges. -/
theorem increment_two_powers {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    (1+t)^s - 1 - t^s ≤ s*t := by
  let f (x : ℝ) := (1+x)^s - x^s - s*x
  have der (x : ℝ) : HasDerivAt f (s*((1+x)^(s-1)-x^(s-1)-1)) x := by
    have h₁ := ((hasDerivAt_id x).const_add 1).rpow_const (p:=s) (Or.inr hs)
    have h₂ := Real.hasDerivAt_rpow_const (x:=x) (p:=s) (Or.inr hs)
    have h₃ := (hasDerivAt_id x).const_mul s
    have h := (h₁.sub h₂).sub h₃
    have he : ((fun y : ℝ=>(1+id y)^s)-(fun y=>y^s))-(fun y=>s*id y) = f := by funext y; rfl
    rw [he] at h
    convert h using 1 <;> simp [f] <;> ring
  have mono : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun x _ => (der x).continuousAt.continuousWithinAt)
        (fun x _ => (der x).hasDerivWithinAt)
    intro x hx
    have hx' : 0≤x := interior_subset hx
    have ha := Real.rpow_add_le_add_rpow (a:=1) (b:=x) zero_le_one hx' (p:=s-1) (by linarith) (by linarith)
    simp only [Real.one_rpow] at ha
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hh := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hs0 : s≠0 := by linarith
  simp only [f,add_zero,Real.one_rpow,Real.zero_rpow hs0,mul_zero,sub_zero] at hh
  linarith

theorem pair_angle {d : ℕ} (u v : Space d) (hu : ‖u‖=1) (hv : ‖v‖=1)
    {t p : ℝ} (ht : 0<t) (hp : 1/2<p) (hp' : p<1)
    (test : ‖u + t^p • v‖ ≤ (1+t)^p) : ⟪u,v⟫ ≤ p*t^(1-p) := by
  have hq : (0:ℝ)≤t^p := Real.rpow_nonneg ht.le _
  have hs := mul_self_le_mul_self (norm_nonneg _) test
  have eig (x : ℝ) (hx : 0≤x) : (x^p)^2 = x^(2*p) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]; norm_num; congr 1; ring
  change ‖u+t^p • v‖ * ‖u+t^p • v‖ ≤ (1+t)^p*(1+t)^p at hs
  rw [← sq,← sq,norm_add_sq_real,hu,norm_smul,hv,Real.norm_eq_abs,abs_of_nonneg hq,
      mul_one,one_pow,real_inner_smul_right,eig t ht.le,eig (1+t) (by linarith)] at hs
  have inc := increment_two_powers (s:=2*p) (by linarith) (by linarith) ht.le
  have mul : t^(1-p)*t^p = t := by rw [←Real.rpow_add ht,sub_add_cancel,Real.rpow_one]
  apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos ht p)).mp
  nlinarith [show p*t^(1-p)*t^p = p*t by rw [mul_assoc,mul]]
theorem weighted_pair_angle {d : ℕ} (u v : Space d) (hu : ‖u‖=1) (hv : ‖v‖=1)
    {a b p : ℝ} (ha : 0<a) (hb : 0<b) (hp : 1/2<p) (hp' : p<1)
    (test : ‖a^p • u+b^p • v‖ ≤ (a+b)^p) : ⟪u,v⟫ ≤ p*(b/a)^(1-p) := by
  apply pair_angle u v hu hv (div_pos hb ha) hp hp'
  have hpA := Real.rpow_pos_of_pos ha p
  apply (mul_le_mul_iff_of_pos_left hpA).mp
  rw [←abs_of_pos hpA,←Real.norm_eq_abs,←norm_smul,smul_add,smul_smul,Real.div_rpow hb.le ha.le]
  rw [show a^p * (b^p / a^p) = b^p by field_simp]
  convert test using 1
  rw [Real.norm_eq_abs, abs_of_pos hpA,←Real.mul_rpow ha.le (by positivity : (0:ℝ)≤1+b/a)]
  congr 1; field_simp
end GS

end
end

/-! ## Gilbert.Counting -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GS
variable {d : ℕ} {ι κ : Type*} [DecidableEq κ]

def blockK (p : ℝ) := 2*((2:ℝ)^p)^2/(2*p-1) + ((2:ℝ)^p)^2

theorem shell_energy (s : Finset ι) (e : ι → Space d) (m : ι → ℝ)
    (unit : ∀ i ∈ s, ‖e i‖=1) {p l : ℝ} (hp : 1/2<p) (hp' : p<1) (hl : 0<l)
    (mass : ∀ i ∈ s, l ≤ m i ∧ m i ≤ 2*l)
    (test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p) :
    (∑ i ∈ s, ∑ j ∈ s, ⟪e i,e j⟫^2) + ‖∑ i ∈ s,e i‖^2 ≤ blockK p * (s.card:ℝ)^(2*p) := by
  have H := projection_block_gram_bound s e unit (A:=2*((2:ℝ)^p)^2/(2*p-1)*(s.card:ℝ)^(2*p-1))
      (fun v hv => by
        simpa only [real_inner_comm v] using shell_squared_projection s m e v hv hp hp' hl mass test)
  have V := shell_vector_sum s m e (by linarith : 0<p) hl mass test
  have V2 := mul_self_le_mul_self (norm_nonneg _) V
  have kpow : (s.card:ℝ) * (s.card:ℝ)^(2*p-1) = (s.card:ℝ)^(2*p) := by
    calc
      _ = (s.card:ℝ)^(1:ℝ)*(s.card:ℝ)^(2*p-1) := by rw [Real.rpow_one]
      _ = (s.card:ℝ)^(1+(2*p-1)) := (Real.rpow_add' (Nat.cast_nonneg _) (by linarith : 1+(2*p-1)≠0)).symm
      _ = _ := by congr 1; ring
  have pk : ((s.card:ℝ)^p)^2 = (s.card:ℝ)^(2*p) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]; norm_num; congr 1; ring
  have hvec : ‖∑ i ∈ s,e i‖^2 ≤ ((2:ℝ)^p)^2*(s.card:ℝ)^(2*p) := by
    rw [←pk, ←mul_pow]; simpa only [sq] using V2
  apply (add_le_add H hvec).trans
  dsimp only [blockK]
  rw [add_mul]
  rw [← mul_assoc, mul_comm (s.card:ℝ),mul_assoc,kpow]

theorem blockK_pos {p : ℝ} (hp : 1/2<p) : 0 < blockK p := by
  unfold blockK
  have h : 0<2*p-1 := by linarith
  positivity

/-- Proposition 2.2, one separated class: the exact squared Gram estimate and the
explicit cardinal bound, uniformly in all the mass shells of the class. -/
theorem separated_class_card (s : Finset ι) (types : Finset κ) (key : ι → κ) (scale : κ → ℝ)
    (maps : ∀ i ∈ s, key i ∈ types) (e : ι → Space d) (m : ι → ℝ)
    (unit : ∀ i ∈ s, ‖e i‖=1) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (scalepos : ∀ c ∈ types, 0 < scale c) (mass : ∀ i ∈ s, scale (key i) ≤ m i ∧ m i ≤ 2*scale (key i))
    (test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p)
    (cross : ∀ i ∈ s, ∀ j ∈ s, key i ≠ key j → ⟪e i,e j⟫ ≤ 1/(2*(d:ℝ))) :
    (s.card:ℝ) ≤ (2*blockK p*d)^(1/(2*(1-p))) := by
  classical
  have D : (1:ℝ)≤d := by exact_mod_cast hd
  have K := blockK_pos hp
  have coeff : 1/(d:ℝ)-1/(2*d)=1/(2*d) := by field_simp <;> ring
  have hlow := gram_polynomial_lower s e unit hd (ε:=1/(2*d)) ((div_le_one (by positivity)).mpr (by linarith))
  rw [coeff] at hlow
  have hupper := polynomial_split s types key maps e unit (by positivity) cross
  have bound : (1/(2*(d:ℝ))) * (s.card:ℝ)^2 ≤ blockK p * (s.card:ℝ)^(2*p) := calc
    _ ≤ _ := hlow.trans hupper
    _ ≤ ∑ c ∈ types, blockK p*((s.filter (fun i => key i=c)).card:ℝ)^(2*p) := by
      apply Finset.sum_le_sum; intro c hc
      let T := s.filter (fun i => key i=c)
      have hT : T ⊆ s := Finset.filter_subset _ _
      exact shell_energy T e m (fun i hi => unit i (hT hi)) hp hp' (scalepos c hc)
        (fun i hi => by simpa only [(Finset.mem_filter.mp hi).2] using mass i (hT hi))
        (fun t ht => test t (ht.trans hT))
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_power_of_card_blocks s types key maps (by linarith)) K.le
  by_cases hzero : s.card=0
  · rw [hzero, Nat.cast_zero]; positivity
  have X : (0:ℝ)<s.card := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hpow : (s.card:ℝ)^(2*(1-p)) ≤ 2*blockK p*d := by
    apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos X (2*p))).mp
    rw [←Real.rpow_add X,show 2*(1-p)+2*p=2 by ring,Real.rpow_two]
    have aux := (div_le_iff₀ (show 0<2*(d:ℝ) by positivity)).mp (show (s.card:ℝ)^2/(2*d) ≤ _ by convert bound using 1; ring)
    linarith [show blockK p*(s.card:ℝ)^(2*p)*(2*d) = 2*blockK p*d*(s.card:ℝ)^(2*p) by ring]
  have E : 0 < 2*(1-p) := by linarith
  have A := Real.rpow_le_rpow (Real.rpow_nonneg X.le _) hpow (show 0 ≤ 1/(2*(1-p)) by positivity)
  rwa [←Real.rpow_mul X.le,mul_one_div_cancel E.ne',Real.rpow_one] at A
end GS

end
end

/-! ## Gilbert.Dyadic -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
def shellLabel (x : ℝ) : ℤ := ⌊Real.logb 2 x⌋
def shellScale (r : ℤ) : ℝ := (2:ℝ)^(r:ℝ)
def spacing (d : ℕ) (p : ℝ) : ℕ := 1+⌈Real.logb 2 (2*p*d)/(1-p)⌉₊
theorem spacing_pos (d : ℕ) (p : ℝ) : 0<spacing d p := by simp [spacing]
theorem shell_bounds {x : ℝ} (hx : 0<x) : shellScale (shellLabel x) ≤ x ∧ x ≤ 2*shellScale (shellLabel x) := by
  have A := Int.floor_le (Real.logb 2 x)
  have B := Int.lt_floor_add_one (Real.logb 2 x)
  constructor
  · exact (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hx).mp A
  · have g := ((Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) hx).mp B).le
    simpa only [shellScale,shellLabel,Real.rpow_add_one (by norm_num : (2:ℝ)≠0),mul_comm] using g

theorem residue_gap {i j : ℤ} {L : ℕ} (h : i<j) (hmod : i%(L:ℤ)=j%(L:ℤ)) :
    i+(L:ℤ)≤j := by
  by_cases hL : L=0
  · subst L; omega
  have hL' : (0:ℤ)<L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have div : i/(L:ℤ)<j/(L:ℤ) := by
    by_contra! h'
    have hu := mul_le_mul_of_nonneg_left h' hL'.le
    have a := Int.emod_add_mul_ediv i L
    have b := Int.emod_add_mul_ediv j L
    omega
  have hu := mul_le_mul_of_nonneg_left (show i/(L:ℤ)+1≤j/(L:ℤ) by omega) hL'.le
  rw [mul_add,mul_one] at hu
  have a := Int.emod_add_mul_ediv i L
  have b := Int.emod_add_mul_ediv j L
  omega

theorem scale_ratio {x y : ℝ} (hx : 0<x) (hy : 0<y) {L : ℕ}
    (gap : shellLabel x + (L:ℤ) ≤ shellLabel y) : x/y ≤ (2:ℝ)^(1-(L:ℝ)) := by
  have A := (shell_bounds hx).2
  have B := (shell_bounds hy).1
  have H : (shellLabel x:ℝ)+(L:ℝ)≤(shellLabel y:ℝ) := by exact_mod_cast gap
  apply (div_le_iff₀ hy).mpr
  calc
    x ≤ (2:ℝ)^((shellLabel x:ℝ)+1) := by simpa only [Real.rpow_add_one (by norm_num : (2:ℝ)≠0),shellScale,mul_comm] using A
    _ ≤ (2:ℝ)^((1-(L:ℝ))+(shellLabel y:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2:ℝ)^(1-(L:ℝ))*shellScale (shellLabel y) := Real.rpow_add (by norm_num) _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left B (by positivity)

theorem spacing_angle {p : ℝ} (hp : 1/2<p) (hp' : p<1) {d : ℕ} (hd : 0<d) :
    p*((2:ℝ)^(1-(spacing d p:ℝ)))^(1-p) ≤ 1/(2*(d:ℝ)) := by
  have D : (0:ℝ)<d := by exact_mod_cast hd
  have P : 0<p := by linarith
  have B : 0 < 2*p*(d:ℝ) := by positivity
  have h := Nat.le_ceil (Real.logb 2 (2*p*d)/(1-p))
  have div := (div_le_iff₀ (by linarith : 0<1-p)).mp h
  have exponent : (1-(spacing d p:ℝ))*(1-p) ≤ -Real.logb 2 (2*p*d) := by
    simp only [spacing,Nat.cast_add,Nat.cast_one]; linarith
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exponent) P.le).trans
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_logb (by norm_num) (by norm_num) B]
  exact le_of_eq (by field_simp <;> ring)
end GS

end
end

/-! ## Gilbert.Degree -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
def classIndex (d : ℕ) (p m : ℝ) : ℤ := shellLabel m % (spacing d p:ℤ)
def oneClassCap (d : ℕ) (p : ℝ) := (2*blockK p*d)^(1/(2*(1-p)))

namespace Network
variable {d : ℕ} (G : Network d)

lemma two_angle (v : Space d) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (opt : G.IsOptimal p)
    {i j : Fin G.n} (hi : G.tail i=v ∨ G.head i=v) (hj : G.tail j=v ∨ G.head j=v) (hne : i≠j) :
    ⟪G.outward v i,G.outward v j⟫ ≤ p*(G.mass j/G.mass i)^(1-p) := by
  apply weighted_pair_angle _ _ (G.outward_unit v i hi) (G.outward_unit v j hj)
    (G.positive i) (G.positive j) hp hp'
  simpa only [Finset.sum_insert (Finset.notMem_singleton.mpr hne),Finset.sum_singleton] using
    G.split_unsigned p (by linarith) opt v {i,j}

theorem card_per_class (v : Space d) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (opt : G.IsOptimal p) (s : Finset (Fin G.n)) (incident : ∀ i ∈ s,G.tail i=v ∨ G.head i=v)
    (c : ℤ) (same : ∀ i ∈ s,classIndex d p (G.mass i)=c) : (s.card:ℝ) ≤ oneClassCap d p := by
  classical
  let key (i : Fin G.n) := shellLabel (G.mass i)
  apply separated_class_card s (s.image key) key shellScale (fun i hi => Finset.mem_image_of_mem _ hi)
    (G.outward v) G.mass (fun i hi => G.outward_unit v i (incident i hi)) hp hp' hd
    (fun r _ => Real.rpow_pos_of_pos (by norm_num) _) (fun i _ => shell_bounds (G.positive i))
    (fun t _ => G.split_unsigned p (by linarith) opt v t)
  have ordered (i : Fin G.n) (hi : i ∈ s) (j : Fin G.n) (hj : j ∈ s) (H : key i<key j) :
      ⟪G.outward v j,G.outward v i⟫ ≤ 1/(2*(d:ℝ)) := by
    have hne : j≠i := by rintro rfl; exact lt_irrefl _ H
    have gap := residue_gap H ((same i hi).trans (same j hj).symm)
    have ratio := scale_ratio (G.positive i) (G.positive j) gap
    exact ((G.two_angle v hp hp' opt (incident j hj) (incident i hi) hne).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (G.positive i).le (G.positive j).le) ratio (by linarith)) (by linarith))).trans
      (spacing_angle hp hp' hd)
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · rw [real_inner_comm]; exact ordered _ hi _ hj h
  · exact ordered _ hj _ hi h

/-- Arbitrary family of incident edges of a truly optimal finite network, with
exact multiplicative dependence on the number of **occupied** residue classes. -/
theorem count_by_occupied (v : Space d) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (opt : G.IsOptimal p) (s : Finset (Fin G.n)) (incident : ∀ i ∈ s,G.tail i=v ∨ G.head i=v) :
    (s.card:ℝ) ≤ ((s.image (fun i => classIndex d p (G.mass i))).card:ℝ) * oneClassCap d p := by
  classical
  let f (i : Fin G.n) := classIndex d p (G.mass i)
  let C := s.image f
  have counts := Finset.card_eq_sum_card_fiberwise (s:=s) (t:=C) (f:=f) (fun i hi => Finset.mem_image_of_mem _ hi)
  have castcounts : (s.card:ℝ) = ∑ c ∈ C, ((s.filter fun i => f i=c).card:ℝ) := by exact_mod_cast counts
  rw [castcounts]
  have h := C.sum_le_card_nsmul (fun c => ((s.filter fun i => f i=c).card:ℝ))
    (oneClassCap d p) (fun c _ => G.card_per_class v hp hp' hd opt _ (fun i hi => incident i (Finset.mem_filter.mp hi).1) c
      (fun _ hi => (Finset.mem_filter.mp hi).2))
  simpa [C,f] using h

/-- Proposition 2.2, the full unrestricted all-vertex degree upper bound, not
merely stars, equal masses, or a relaxed vector-family theorem. -/
theorem degree_upper (v : Space d) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (opt : G.IsOptimal p) : (G.degree v:ℝ) ≤ spacing d p * oneClassCap d p := by
  classical
  let s := Finset.univ.filter (fun i => G.tail i=v ∨ G.head i=v)
  have cap := G.count_by_occupied v hp hp' hd opt s (fun _ hi => (Finset.mem_filter.mp hi).2)
  have K := blockK_pos hp
  have capNonneg : 0 ≤ oneClassCap d p := Real.rpow_nonneg (by positivity) _
  apply cap.trans (mul_le_mul_of_nonneg_right _ capNonneg)
  let L := spacing d p
  have hL : (0:ℤ)<L := by exact_mod_cast spacing_pos d p
  have incl : s.image (fun i => classIndex d p (G.mass i)) ⊆ Finset.Icc (0:ℤ) ((L:ℤ)-1) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨Int.emod_nonneg _ hL.ne', by
      have := Int.emod_lt_of_pos (shellLabel (G.mass i)) hL
      change shellLabel (G.mass i) % (L:ℤ) ≤ (L:ℤ)-1; omega⟩
  have ci := Finset.card_le_card incl
  rw [Int.card_Icc] at ci
  have hl : (((L:ℤ)-1+1-0).toNat) = L := by omega
  rw [hl] at ci
  exact_mod_cast ci
end Network
end GS

end
end

/-! ## Gilbert.Restricted -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {ι : Type*}

/-- If every mass is at most R times every other, the number of nonempty
dyadic shells is at most 1+ceil(log₂ R); floor/ceil endpoints are retained. -/
theorem shell_count_ratio (s : Finset ι) (m : ι → ℝ) (pos : ∀ i ∈ s, 0 < m i) {R : ℝ} (hR : 1≤R)
    (ratio : ∀ i ∈ s, ∀ j ∈ s, m i ≤ R*m j) :
    (s.image (fun i => shellLabel (m i))).card ≤ 1+⌈Real.logb 2 R⌉₊ := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha,hmin⟩ := s.exists_min_image m hs
    let Q : ℕ := ⌈Real.logb 2 R⌉₊
    have rpos : 0<R := by linarith
    have incl : s.image (fun i => shellLabel (m i)) ⊆ Finset.Icc (shellLabel (m a)) (shellLabel (m a)+(Q:ℤ)) := by
      intro w hw; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      apply Finset.mem_Icc.mpr
      refine ⟨Int.floor_le_floor (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pos _ ha) (hmin _ hi)),?_⟩
      have hstep := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pos _ hi) (ratio _ hi _ ha)
      rw [Real.logb_mul rpos.ne' (pos a ha).ne'] at hstep
      have ceil := Nat.le_ceil (Real.logb 2 R)
      have hbound : Real.logb 2 (m i) ≤ Real.logb 2 (m a)+((Q:ℤ):ℝ) := by
        push_cast; change Real.logb 2 (m i) ≤ Real.logb 2 (m a)+(Q:ℝ)
        linarith
      have h := Int.floor_le_floor hbound
      rwa [Int.floor_add_intCast] at h
    have h := Finset.card_le_card incl
    rw [Int.card_Icc] at h
    change _ ≤ 1+Q
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

namespace Network
variable {d : ℕ} (G : Network d)
theorem outgoing_count_limits {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (opt : G.IsOptimal p) (v : Space d) {H : ℕ} {R : ℝ} (hR : 1≤R)
    (restr : G.restricted v (some H) (some R)) :
    (((Finset.univ.filter fun j => G.tail j=v).card):ℝ) ≤
        (min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)):ℕ)*oneClassCap d p := by
  classical
  let s := Finset.univ.filter (fun i => G.tail i=v)
  let f (j : Fin G.n) := classIndex d p (G.mass j)
  have inc : ∀ j ∈ s, G.tail j=v ∨ G.head j=v := fun _ hj => Or.inl (Finset.mem_filter.mp hj).2
  have upper := G.count_by_occupied v hp hp' hd opt s inc
  have K := blockK_pos hp
  have cap : 0≤oneClassCap d p := Real.rpow_nonneg (by positivity) _
  apply upper.trans (mul_le_mul_of_nonneg_right _ cap)
  exact_mod_cast (show (s.image f).card ≤ min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)) by
    apply le_min
    · have L := spacing_pos d p
      have incl : s.image f ⊆ Finset.Icc (0:ℤ) ((spacing d p:ℤ)-1) := by
        intro y hy; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_Icc.mpr ⟨Int.emod_nonneg _ (by exact_mod_cast L.ne'),?_⟩
        change shellLabel (G.mass i) % (spacing d p:ℤ) ≤ _
        have := Int.emod_lt_of_pos (shellLabel (G.mass i)) (by exact_mod_cast L : (0:ℤ)<spacing d p)
        omega
      have Q := Finset.card_le_card incl
      rw [Int.card_Icc] at Q; omega
    · apply le_min
      · have h := restr.1 H (by simp)
        have h' : (s.image f).card ≤ (s.image G.mass).card := by
          change (s.image ((classIndex d p) ∘ G.mass)).card ≤ _
          rw [←Finset.image_image]; exact Finset.card_image_le
        exact h'.trans h
      · let k (j : Fin G.n) := shellLabel (G.mass j)
        have h := shell_count_ratio s G.mass (fun i _ => G.positive i) hR (fun i hi j hj =>
          restr.2 R (by simp) _ (Finset.mem_image_of_mem G.mass hi) _ (Finset.mem_image_of_mem G.mass hj))
        have h' : (s.image f).card ≤ (s.image k).card := by
          change (s.image ((fun z : ℤ => z%(spacing d p:ℤ)) ∘ k)).card ≤ _
          rw [←Finset.image_image]; exact Finset.card_image_le
        exact h'.trans h)
end Network
end GS

end
end

/-! ## Gilbert.Statements -/

@[expose] public section
noncomputable section
open scoped Topology
open Filter Set
namespace GS

/-- Realized degrees in arbitrary optimal networks for the paper's cost. -/
def branchDegrees (d : ℕ) (p : ℝ) : Set ℕ :=
 {n | ∃ (G : Network d) (v : Space d), G.IsOptimal p ∧ G.IsBranch v ∧ G.degree v = n}

/-- The number counted here is the number of outgoing edges, exactly B₁−1. -/
def starSinkCounts (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : Set ℕ :=
 {n | ∃ (G : Network d) (z v : Space d), G.IsOptimal p ∧ G.IsSingleSourceStar z v ∧
       G.restricted v H R ∧ G.degree v = n + 1}

def sourceDegrees (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : Set ℕ :=
 {n | ∃ (G : Network d) (z : Space d), G.IsOptimal p ∧ G.IsOnlySource z ∧
       G.restricted z H R ∧ G.degree z = n}

def equalMassCounts (d : ℕ) (p : ℝ) : Set ℕ := starSinkCounts d p (some 1) (some 1)

/-- Upper bounds apply to every attained degree; lower bounds demand an actual network. -/
def between (A : Set ℕ) (L U : ℝ) : Prop :=
  (∀ n ∈ A, (n:ℝ) ≤ U) ∧ ∃ n ∈ A, L ≤ (n:ℝ)

def massFactor (d : ℕ) (H : Option ℕ) (R : Option ℝ) : ℝ :=
  min (Real.log d) (min (H.elim (Real.log d) fun h => (h:ℝ)) (R.elim (Real.log d) fun r => 1+Real.log r))

/-- Paper V2 Theorem 1.1 expressed using attainable degrees and constants rather
than assuming maximal degrees exist. Option.none represents an unrestricted parameter. -/
def FixedExponentClaim : Prop :=
  ∀ p : ℝ, 1/2 < p → p < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ d : ℕ in atTop, let D := (d:ℝ)^(1/(2*(1-p))); let X := D * Real.log d
                        between (branchDegrees d p) (c*X) (C*X) ∧
                        between ((fun n : ℕ => n+1) '' starSinkCounts d p none none) (c*X) (C*X) ∧
                        between (sourceDegrees d p none none) (c*X) (C*X) ∧
                        ∀ H R, (∀ h ∈ H, 1 ≤ h) → (∀ r ∈ R, 1 ≤ r) →
                          let Y := D * massFactor d H R
                          between (starSinkCounts d p H R) (c*Y) (C*Y) ∧
                          between (sourceDegrees d p H R) (c*Y) (C*Y)

/-- The actual finite greatest equal-mass count is demanded separately; no
unbounded family can pass merely because Nat.sSup defaults to zero. -/
def jointTarget : Prop :=
  ∃ N : ℕ → ℝ → ℕ, (∀ d ≥ 2, ∀ p ∈ Set.Ioo (1/2:ℝ) 1, IsGreatest (equalMassCounts d p) (N d p)) ∧
    (∀ (d : ℕ → ℕ) (p : ℕ → ℝ), Tendsto d atTop atTop →
       (∀ t, p t ∈ Set.Ioo (1/2:ℝ) 1) → Tendsto p atTop (𝓝 1) →
       (Tendsto (fun t => ((N (d t) (p t) : ℝ)^(2*(1-p t))-1) / ((1-p t)*(d t:ℝ))) atTop (𝓝 1)) ∧
       ∀ c : ℝ, 0 ≤ c → Tendsto (fun t => (1-p t)*(d t:ℝ)) atTop (𝓝 c) →
         Tendsto (fun t => Real.log (N (d t) (p t)) / (d t:ℝ)) atTop
           (𝓝 (if c=0 then 1/2 else Real.log (1+c)/(2*c)))) ∧
    (∃ D : ℕ → ℕ, (∀ d ≥ 2, IsGreatest ((N d) '' Set.Ioo (1/2:ℝ) 1) (D d)) ∧
       Tendsto (fun d : ℕ => Real.log (D d) / (d:ℝ)) atTop (𝓝 (1/2:ℝ)))
end GS

end
end

/-! ## Gilbert.UpperConsequences -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS

theorem block_constant {p : ℝ} (hp : 1/2 < p) :
    2*blockK p = (2:ℝ)^(2*p+1)*(2*p+1)/(2*p-1) := by
  have h : 2*p-1≠0 := by linarith
  have hp2 : ((2:ℝ)^p)^2=(2:ℝ)^(2*p) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]; norm_num; congr 1; ring
  rw [blockK,hp2,Real.rpow_add_one (by norm_num : (2:ℝ)≠0)]
  field_simp <;> ring

/-- The absolute constants are allowed to depend on p, but not on d. -/
theorem log_spacing {p : ℝ} (hp : 1/2<p) (hp' : p<1) :
    ∃ C:ℝ, 0<C ∧ ∀ d:ℕ, 2≤d → (spacing d p:ℝ) ≤ C*Real.log d := by
  let a := 1-p
  let b := Real.log 2
  have ha : 0<a := by dsimp [a];linarith
  have hb : 0<b := Real.log_pos (by norm_num)
  have P : 0<2*p := by linarith
  let C := 2/b + 2/(a*b)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro d hd
  have D : (2:ℝ)≤d := by exact_mod_cast hd
  have D' : (0:ℝ)<d := by linarith
  have blog : b ≤ Real.log d := Real.log_le_log (by norm_num) D
  have xlog : Real.log (2*p) ≤ b := Real.log_le_log P (by linarith)
  have harg : 0≤Real.logb 2 (2*p*d)/a := by
    apply div_nonneg _ ha.le
    apply Real.logb_nonneg (by norm_num)
    nlinarith
  have ceil := (Nat.ceil_lt_add_one harg).le
  have rwl : Real.logb 2 (2*p*d) = (Real.log (2*p)+Real.log d)/b := by
    rw [Real.logb,Real.log_mul P.ne' D'.ne']
  rw [rwl] at ceil
  simp only [spacing, Nat.cast_add, Nat.cast_one]
  change 1+⌈Real.logb 2 (2*p*d)/a⌉₊ ≤ C*Real.log d
  have calc0 : 1 + (⌈Real.logb 2 (2*p*d)/a⌉₊:ℝ) ≤ 2+(Real.log (2*p)+Real.log d)/b/a := by
    rw [rwl]; linarith
  apply calc0.trans
  dsimp only [C]
  rw [add_mul]
  apply add_le_add
  · calc 2 = (2/b)*b := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left blog (by positivity)
  · calc
       _ ≤ (2*Real.log d)/b/a := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hb.le) ha.le
       _ = _ := by ring

theorem unrestricted_fixed_upper {p : ℝ} (hp : 1/2<p) (hp' : p<1) :
    ∃ C:ℝ, 0<C ∧ ∀ d:ℕ, 2≤d → ∀ G:Network d, ∀ v:Space d, G.IsOptimal p →
    (G.degree v:ℝ) ≤ C*(d:ℝ)^(1/(2*(1-p)))*Real.log d := by
  obtain ⟨C,hC,hc⟩ := log_spacing hp hp'
  let A := (2*blockK p)^(1/(2*(1-p)))
  have K := blockK_pos hp
  have Apos : 0<A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C*A, mul_pos hC Apos,?_⟩
  intro d hd G v opt
  have D : 0<d := by omega
  have eqcap : oneClassCap d p = A*(d:ℝ)^(1/(2*(1-p))) := by
    exact Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
  have h := G.degree_upper v hp hp' D opt
  rw [eqcap] at h
  apply h.trans
  convert mul_le_mul_of_nonneg_right (hc d hd)
    (mul_nonneg Apos.le (Real.rpow_nonneg (Nat.cast_nonneg d) (1/(2*(1-p))))) using 1
  ring

namespace Network
variable {d : ℕ} (G : Network d)
theorem star_outgoing_degree {z v : Space d} (star : G.IsSingleSourceStar z v) :
    G.degree v = ((Finset.univ.filter fun j => G.tail j=v).card)+1 := by
  classical
  obtain ⟨_,_,hne,⟨j,ht,hh⟩,all⟩ := star
  let s := Finset.univ.filter (fun j => G.tail j=v)
  have dis : j ∉ s := by
    intro hj; exact hne (ht.symm.trans (Finset.mem_filter.mp hj).2)
  have eq : (Finset.univ.filter fun k => G.tail k=v ∨ G.head k=v) = insert j s := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,s]
    constructor
    · intro _
      rcases all k with H|H
      · exact Or.inl (G.simple k j (Or.inl ⟨H.1.trans ht.symm,H.2.trans hh.symm⟩))
      · exact Or.inr H.1
    · rintro (rfl|h)
      · exact Or.inr hh
      · exact Or.inl h
  rw [degree,eq,Finset.card_insert_of_notMem dis]

end Network
theorem restricted_star_count_upper {d : ℕ} {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    {H : ℕ} {R : ℝ} (hR : 1≤R) {n : ℕ} (hn : n ∈ starSinkCounts d p (some H) (some R)) :
    (n:ℝ) ≤ (min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)):ℕ)*oneClassCap d p := by
  obtain ⟨G,z,v,opt,star,restr,num⟩ := hn
  have eq := G.star_outgoing_degree star
  have s : (Finset.univ.filter fun j => G.tail j=v).card = n := by omega
  simpa only [s] using G.outgoing_count_limits hp hp' hd opt v hR restr
end GS

end
end

/-! ## Gilbert.SourceBound -/

@[expose] public section
noncomputable section
namespace GS
namespace Network
variable {d : ℕ} (G : Network d)
theorem source_outgoing_degree {p : ℝ} (hp : 0<p) (opt : G.IsOptimal p) {z : Space d}
    (hz : G.IsOnlySource z) : G.degree z = (Finset.univ.filter fun j => G.tail j=z).card := by
  classical
  unfold degree
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact or_iff_left (G.source_no_incoming hp opt hz j)
end Network

theorem restricted_source_upper {d : ℕ} {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    {H : ℕ} {R : ℝ} (hR : 1≤R) {n : ℕ} (hn : n ∈ sourceDegrees d p (some H) (some R)) :
    (n:ℝ) ≤ (min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)):ℕ)*oneClassCap d p := by
  obtain ⟨G,z,opt,source,restr,num⟩ := hn
  have eq := G.source_outgoing_degree (by linarith : 0<p) opt source
  have s : (Finset.univ.filter fun j => G.tail j=z).card = n := eq.symm.trans num
  simpa only [s] using G.outgoing_count_limits hp hp' hd opt z hR restr
end GS

end
end

/-! ## Gilbert.EqualReduction -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- Equal-mass free-star necessary conditions: realization of the geometric
subset tests and the equality in full balance, as used in V2 §4.1. -/
theorem equal_mass_reduction {d n : ℕ} {p : ℝ} (hp : 0<p) (hn : n ∈ equalMassCounts d p) :
    2 ≤ n ∧ ∃ (q : ℕ) (s : Finset (Fin q)) (e : Fin q → Space d) (u : Space d),
      s.card=n ∧ (∀ i ∈ s, ‖e i‖=1) ∧ ‖u‖=1 ∧ (∑ i ∈ s,e i) = (n:ℝ)^p • u ∧
      ∀ t ⊆ s, ‖∑ i ∈ t,e i‖ ≤ (t.card:ℝ)^p := by
  classical
  obtain ⟨G,z,v,opt,hstar,restr,hn⟩ := hn
  have degree := G.star_outgoing_degree hstar
  obtain ⟨_,⟨free,branch⟩,zv,⟨j,hjt,hjh⟩,all⟩ := hstar
  have n2 : 2≤n := by omega
  let s := Finset.univ.filter (fun i => G.tail i=v)
  have scard : s.card=n := by dsimp only [s]; omega
  have outs (i : Fin G.n) (hi : i ∈ s) : G.tail i=v := (Finset.mem_filter.mp hi).2
  have nj : j ∉ s := by intro h; exact zv (hjt.symm.trans (outs _ h))
  have parts : (Finset.univ : Finset (Fin G.n))=insert j s := by
    ext k; simp only [Finset.mem_univ,Finset.mem_insert,true_iff]
    rcases all k with h|h
    · exact Or.inl (G.simple k j (Or.inl ⟨h.1.trans hjt.symm,h.2.trans hjh.symm⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0<s.card by omega)
  let m := G.mass k
  have mpos : 0 < m := G.positive k
  have hm (i : Fin G.n) (hi : i ∈ s) : G.mass i=m := by
    have hR := restr.2 1 (by simp)
    have mi : G.mass i ∈ G.outgoingMasses v := Finset.mem_image_of_mem _ hi
    have mk : m ∈ G.outgoingMasses v := Finset.mem_image_of_mem _ hk
    exact le_antisymm (by simpa using hR _ mi _ mk) (by simpa using hR _ mk _ mi)
  have jin : G.signedIn v j=G.mass j := by
    have : G.tail j≠v := fun h => zv (hjt.symm.trans h)
    simp [Network.signedIn,hjh,this]
  have sout (i : Fin G.n) (hi : i ∈ s) : G.signedIn v i = -m := by
    have hh : G.head i≠v := fun h => G.loopless i ((outs i hi).trans h.symm)
    simp [Network.signedIn,hh,outs i hi,hm i hi]
  have jm : G.mass j = n*m := by
    have h := G.boundary_signed v
    rw [free,parts,Finset.sum_insert nj,jin,Finset.sum_congr rfl sout] at h
    simp only [Finset.sum_const,nsmul_eq_mul,scard] at h
    linarith
  let e := G.outward v
  let u := -e j
  have unit : ‖u‖=1 := by simp only [u,norm_neg,e,G.outward_unit v j (Or.inr hjh)]
  have bal := G.balance_vector hp opt free
  rw [parts,Finset.sum_insert nj,jm] at bal
  have weighted (t : Finset (Fin G.n)) (ht : t⊆s) :
      (∑ i ∈ t, G.mass i^p • G.outward v i) = m^p • ∑ i ∈ t,e i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i hi; rw [hm i (ht hi)]
  rw [weighted s (by rfl), Real.mul_rpow (Nat.cast_nonneg _) mpos.le] at bal
  refine ⟨n2,G.n,s,e,u,scard,fun i hi => G.outward_unit v i (Or.inl (outs i hi)),unit,?_,?_⟩
  · have P := Real.rpow_pos_of_pos mpos p
    apply (smul_right_injective (Space d) P.ne')
    dsimp only [u]
    rw [smul_neg, smul_neg,smul_smul,mul_comm]
    exact eq_neg_of_add_eq_zero_right bal
  · intro t ht
    have h := G.split_unsigned p hp.le opt v t
    rw [weighted t ht,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos mpos p)] at h
    rw [Finset.sum_congr rfl (fun i hi => hm i (ht hi)),Finset.sum_const,nsmul_eq_mul,
      Real.mul_rpow (Nat.cast_nonneg _) mpos.le,mul_comm ((t.card:ℝ)^p)] at h
    exact (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos mpos p)).mp h
end GS

end
end

/-! ## Gilbert.Centered -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d : ℕ} {ι : Type*}

/-- Deterministic part of the equal-mass cap argument: omit one direction and
use the supporting tangent of x^p at n. The use of free-star balance is essential. -/
theorem single_omission (s : Finset ι) (e : ι → Space d) (u : Space d) (unit : ‖u‖=1)
    {p : ℝ} (hp : 0<p) (hp' : p≤1)
    (bal : (∑ j ∈ s,e j)=(s.card:ℝ)^p • u)
    (test : ∀ t⊆s, ‖∑ j ∈ t,e j‖ ≤ (t.card:ℝ)^p) {i : ι} (hi : i∈s) :
    p*(s.card:ℝ)^(p-1) ≤ ⟪u,e i⟫ := by
  classical
  have hn : 1≤ s.card := Finset.one_le_card.mpr ⟨i,hi⟩
  have T := test (s.erase i) (Finset.erase_subset _ _)
  have eq : (∑ j ∈ s.erase i,e j)=(s.card:ℝ)^p • u-e i := by
    rw [←bal]; exact eq_sub_of_add_eq' (Finset.add_sum_erase s e hi)
  rw [eq,Finset.card_erase_of_mem hi,Nat.cast_sub hn,Nat.cast_one] at T
  have h := (real_inner_le_norm u ((s.card:ℝ)^p • u-e i)).trans_eq (show ‖u‖*‖(s.card:ℝ)^p • u-e i‖ = _ by rw [unit,one_mul])
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one] at h
  linarith [pow_increment (by exact_mod_cast hn : (1:ℝ)≤ s.card) hp hp']

/-- Each centered vector and their total quadratic energy, prior to averaging
over cap directions. -/
theorem centered_geometry (s : Finset ι) (e : ι → Space d) (u : Space d) (unit : ‖u‖=1)
    {p : ℝ} (hp : 0<p) (hp' : p≤1) (spos : 0<s.card) (units : ∀ i∈s,‖e i‖=1)
    (bal : (∑ j ∈ s,e j)=(s.card:ℝ)^p • u)
    (test : ∀ t⊆s, ‖∑ j ∈ t,e j‖ ≤ (t.card:ℝ)^p) :
    let b := (s.card:ℝ)^(p-1)
    let z := fun i => e i - b • u
    (∑ i ∈ s,z i)=0 ∧ (∑ i ∈ s,‖z i‖^2)=(s.card:ℝ)*(1-b^2) ∧
    ∀ i ∈ s, ‖z i‖^2 ≤ 1-b^2+2*(1-p)*b^2 := by
  classical
  let b := (s.card:ℝ)^(p-1)
  have hsp : (0:ℝ)<s.card := by exact_mod_cast spos
  have bpos := Real.rpow_pos_of_pos hsp (p-1)
  have nb : (s.card:ℝ)*b=(s.card:ℝ)^p := by
    dsimp only [b]; rw [Real.rpow_sub_one hsp.ne']; field_simp
  have bunit : ‖b • u‖=b := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos bpos,unit,mul_one]
  have norm2 (i : ι) (hi : i∈s) : ‖e i - b • u‖^2 = (1+b^2)-2*b*⟪u,e i⟫ := by
    rw [norm_sub_sq_real,units i hi,one_pow,bunit,real_inner_smul_right,real_inner_comm (e i)]; ring
  constructor
  · change (∑ i ∈ s,(e i-b • u))=0
    rw [Finset.sum_sub_distrib,bal,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,nb,sub_self]
  constructor
  · change (∑ i ∈ s,‖e i-b • u‖^2) = (s.card:ℝ)*(1-b^2)
    rw [Finset.sum_congr rfl norm2,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      ←Finset.mul_sum,←inner_sum,bal,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,←nb]
    ring
  · intro i hi; change ‖e i-b • u‖^2 ≤ _
    rw [norm2 i hi]
    have h := single_omission s e u unit hp hp' bal test hi
    change p*b ≤ _ at h
    change _ ≤ 1-b^2+2*(1-p)*b^2
    nlinarith [mul_le_mul_of_nonneg_left h bpos.le]
end GS

end
end

/-! ## Gilbert.BalancedCut -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- Midpoint form of the concavity of the power function. -/
theorem two_power_jensen {x y q : ℝ} (hx : 0≤x) (hy : 0≤y) (hs : x+y=1) (hq : 0≤q) (hq' : q≤1) :
    x^q+y^q ≤ (2:ℝ)^(1-q) := by
  have bound (a : ℝ) (ha : 0≤a) : (2:ℝ)^q*a^q ≤ 1+q*(2*a-1) := by
    rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) ha]
    convert rpow_one_add_le_one_add_mul_self (s:=2*a-1) (by linarith) hq hq' using 1
    rw [show 1+(2*a-1)=2*a by ring]
  apply (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) q)).mp
  rw [mul_add,←Real.rpow_add (by norm_num : (0:ℝ)<2),show q+(1-q)=1 by ring,Real.rpow_one]
  nlinarith [bound x hx,bound y hy,show q*(2*x-1)+q*(2*y-1)=0 by calc
    _=2*q*((x+y)-1) := by ring
    _=0 := by rw [hs]; ring]

/-- A two-cell exact cap trial. The linear terms cancel between complementary
subsets; this cancellation is what remains uniform even when p approaches 1. -/
theorem complementary_cut {d : ℕ} (u Z : Space d) (unit : ‖u‖=1) {b p x y : ℝ}
    (hb : 0<b) (hp : 1/2<p) (hp' : p≤1) (hx : 0<x) (hy : 0<y) (hs : x+y=1)
    (left : ‖(b*x) • u + Z‖ ≤ b*x^p) (right : ‖(b*y) • u-Z‖ ≤ b*y^p) :
    4*‖Z‖^2 ≤ b^2*((2:ℝ)^(2*(1-p))-1) := by
  have part (w : Space d) (t : ℝ) (ht : 0<t) (H : ‖(b*t) • u+w‖ ≤ b*t^p) :
      2*b*⟪u,w⟫+‖w‖^2/t ≤ b^2*(t^(2*p-1)-t) := by
    have sqH := mul_self_le_mul_self (norm_nonneg _) H
    rw [←sq,←sq,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hb ht),unit,mul_one,real_inner_smul_left] at sqH
    have ep : t^(2*p-1)*t=(t^p)^2 := by
      rw [Real.rpow_sub_one ht.ne',div_mul_cancel₀ _ ht.ne',←Real.rpow_natCast,←Real.rpow_mul ht.le]; norm_num; congr 1; ring
    apply (mul_le_mul_iff_of_pos_right ht).mp
    rw [add_mul,div_mul_cancel₀ _ ht.ne']
    nlinarith [show b^2*(t^(2*p-1)-t)*t=b^2*((t^p)^2-t^2) by rw [mul_assoc,sub_mul,ep]; ring]
  have l := part Z x hx left
  have r := part (-Z) y hy (by simpa only [sub_eq_add_neg] using right)
  rw [inner_neg_right,norm_neg] at r
  have coeff : (4:ℝ) ≤ 1/x+1/y := by
    have four : 4*x*y ≤ 1 := by nlinarith [sq_nonneg (x-y),show (x+y)^2=1 by rw [hs];norm_num]
    apply (mul_le_mul_iff_of_pos_right (mul_pos hx hy)).mp
    have id : (1/x+1/y)*(x*y) = y+x := by field_simp
    rw [id]; linarith
  have j := two_power_jensen hx.le hy.le hs (q:=2*p-1) (by linarith) (by linarith)
  rw [show 1-(2*p-1)=2*(1-p) by ring] at j
  calc
    _ ≤ (1/x+1/y)*‖Z‖^2 := mul_le_mul_of_nonneg_right coeff (sq_nonneg _)
    _ = ‖Z‖^2/x+‖Z‖^2/y := by ring
    _ ≤ b^2*(x^(2*p-1)+y^(2*p-1)-1) := by
      linarith [show b^2*(x^(2*p-1)-x)+b^2*(y^(2*p-1)-y)=b^2*(x^(2*p-1)+y^(2*p-1)-1) by rw [←hs];ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b)
end GS

end
end

/-! ## Gilbert.SubsetVariance -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {ι : Type*} {d : ℕ}

theorem subset_variance (s : Finset ι) (e : ι → Space d) (u : Space d) (unit : ‖u‖=1)
    {p : ℝ} (hp : 1/2<p) (hp' : p<1) (sp : 0<s.card)
    (bal : ∑ i ∈ s,e i = (s.card:ℝ)^p • u)
    (test : ∀ t ⊆ s, ‖∑ i ∈ t,e i‖ ≤ (t.card:ℝ)^p)
    (t : Finset ι) (ht : t⊆s) :
    let n := (s.card:ℝ); let b := n^(p-1)
    4*‖∑ i ∈ t,(e i-b • u)‖^2 ≤ n^2*b^2*((2:ℝ)^(2*(1-p))-1) := by
  classical
  let n : ℝ := s.card
  let b := n^(p-1)
  let z := fun i => e i-b • u
  have N : 0<n := by dsimp only [n]; exact_mod_cast sp
  have nn : n≠0 := N.ne'
  have B : 0<b := Real.rpow_pos_of_pos N _
  have nb : n*b=n^p := by dsimp only [b]; rw [Real.rpow_sub_one nn]; field_simp
  have total : ∑ i ∈ s,z i=0 := by
    dsimp only [z]; rw [Finset.sum_sub_distrib,bal,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    change n^p • u-(n*b) • u=0; rw [nb,sub_self]
  let t' := s\t
  let x := (t.card:ℝ)/n
  let y := (t'.card:ℝ)/n
  have sumxy : x+y=1 := by
    have h : (t'.card:ℝ)+(t.card:ℝ)=n := by dsimp only [t',n]; exact_mod_cast Finset.card_sdiff_add_card_eq_card ht
    dsimp only [x,y]; rw [←add_div,add_comm,h,div_self nn]
  have cpos : 0≤(2:ℝ)^(2*(1-p))-1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by linarith))
  have bound0 : 0≤n^2*b^2*((2:ℝ)^(2*(1-p))-1) := by positivity
  change 4*‖∑ i ∈ t,z i‖^2 ≤ _
  by_cases tp : t.Nonempty
  · by_cases cp : t'.Nonempty
    · have X : 0<x := div_pos (by exact_mod_cast Finset.card_pos.mpr tp) N
      have Y : 0<y := div_pos (by exact_mod_cast Finset.card_pos.mpr cp) N
      have identity (T : Finset ι) :
          (b*((T.card:ℝ)/n)) • u + n⁻¹ • (∑ i ∈ T,z i) = n⁻¹ • (∑ i ∈ T,e i) := by
        dsimp only [z]
        rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_sub,smul_smul]
        rw [show b*((T.card:ℝ)/n)=n⁻¹*((T.card:ℝ)*b) by ring]; abel
      have htest (T : Finset ι) (hT : T⊆s) :
          ‖(b*((T.card:ℝ)/n)) • u + n⁻¹ • ∑ i ∈ T,z i‖ ≤ b*((T.card:ℝ)/n)^p := by
        rw [identity,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr N),Real.div_rpow (Nat.cast_nonneg _) N.le]
        apply (mul_le_mul_of_nonneg_left (test T hT) (inv_nonneg.mpr N.le)).trans
        apply le_of_eq
        rw [←nb]; field_simp <;> ring
      have cmp : ∑ i ∈ t',z i = -∑ i ∈ t,z i := by
        change ∑ i ∈ s\t,z i = _
        rw [Finset.sum_sdiff_eq_sub ht,total,zero_sub]
      have r := htest t' Finset.sdiff_subset
      rw [cmp,smul_neg,←sub_eq_add_neg] at r
      have cut := complementary_cut u (n⁻¹ • (∑ i ∈ t,z i)) unit B hp hp'.le X Y sumxy (htest t ht) r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr N)] at cut
      have hh := mul_le_mul_of_nonneg_left cut (sq_nonneg n)
      change 4*‖∑ i ∈ t,z i‖^2 ≤ n^2*b^2*((2:ℝ)^(2*(1-p))-1)
      convert hh using 1
      · field_simp
      · rw [mul_assoc (n^2)]
    · have he := Finset.not_nonempty_iff_eq_empty.mp cp
      have h := Finset.sum_sdiff ht (f:=z)
      change (∑ i ∈ t',z i)+(∑ i ∈ t,z i) = _ at h
      rw [he,Finset.sum_empty,zero_add,total] at h
      simpa [h] using bound0
  · have he := Finset.not_nonempty_iff_eq_empty.mp tp
    simpa [he] using bound0
end GS

end
end
