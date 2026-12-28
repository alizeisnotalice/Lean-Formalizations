module
public import R564R566.Radix
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566

/-- Actual injectivity on the bounded infinite mixed-radix set of finite digit vectors. -/
theorem radix_injective {H b : ℕ→ℕ} {P₀ : ℕ} (hP : 0<P₀)
    (hb : ∀ i,4*H i+1 < b i) :
    Set.InjOn (radixEncode (radixPos b P₀)) {x:ℕ→₀ℤ | ∀ i, |x i|≤(H i:ℤ)} := by
  classical
  intro x hx y hy he
  by_contra hn
  let D := (x-y).support
  have hd : D.Nonempty := by
    by_contra h
    have hz : x-y=0 := Finsupp.support_eq_empty.mp (not_nonempty_iff_eq_empty.mp h)
    exact hn (sub_eq_zero.mp hz)
  let l := D.max' hd
  have hl : l∈D := max'_mem D hd
  have hxy : x l ≠ y l := by
    have h := Finsupp.mem_support_iff.mp hl
    simpa [Finsupp.sub_apply,sub_ne_zero] using h
  -- Above the highest differing digit the two vectors agree (not necessarily zero).
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ i≥N, x i=0 ∧ y i=0 := by
    let U := x.support ∪ y.support
    refine ⟨U.sup id + 1, ?_⟩
    intro i hi
    have hnU : i∉U := fun h=>by have := le_sup (f:=id) h; simp only [id_eq] at this; omega
    change i ∉ x.support ∪ y.support at hnU
    simp only [mem_union,not_or] at hnU
    exact ⟨Finsupp.notMem_support_iff.mp hnU.1,Finsupp.notMem_support_iff.mp hnU.2⟩
  have hEq : ∀ i>l, x i=y i := by
    intro i hi
    by_contra h
    have hm : i∈D := Finsupp.mem_support_iff.mpr (by simpa [Finsupp.sub_apply,sub_ne_zero] using h)
    exact (not_lt_of_ge (le_max' D i hm)) hi
  have hN' : l < max N (l+1) := by omega
  let M := max N (l+1)
  have hprefix : radixEncodePrefix (radixPos b P₀) M x =
      radixEncodePrefix (radixPos b P₀) M y := by
    rw [←radixEncode_eq_prefix _ x M (fun i hi=>(hN i (by omega)).1),
        ←radixEncode_eq_prefix _ y M (fun i hi=>(hN i (by omega)).2)]
    exact he
  have hshort : radixEncodePrefix (radixPos b P₀) (l+1) x =
      radixEncodePrefix (radixPos b P₀) (l+1) y := by
    unfold radixEncodePrefix at hprefix ⊢
    have hs : range (l+1) ⊆ range M := range_mono (by omega)
    have hlarge : (∑ i∈range M, (radixPos b P₀ i:ℤ)*(x i-y i))=0 := by
      simp_rw [mul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr hprefix
    have hsmall : (∑ i∈range (l+1), (radixPos b P₀ i:ℤ)*(x i-y i))=0 := by
      rw [sum_subset hs (fun i hi hn=>by
        have hh : l < i := by simp only [mem_range,not_lt] at hn; omega
        rw [hEq i hh,sub_self,mul_zero])]
      exact hlarge
    simp_rw [mul_sub,sum_sub_distrib] at hsmall
    exact sub_eq_zero.mp hsmall
  have hb' : ∀ i,0<b i := fun i=>(by have hh:=hb i; omega)
  have hp : (0:ℤ)<radixPos b P₀ l := by exact_mod_cast radixPos_pos hP hb' l
  rcases lt_or_gt_of_ne hxy with h|h
  · have hh := radix_highest_difference hP hb l y x (fun i _=>hy i) (fun i _=>hx i) h
    rw [hshort] at hh; linarith
  · have hh := radix_highest_difference hP hb l x y (fun i _=>hx i) (fun i _=>hy i) h
    rw [hshort] at hh; linarith

theorem radixEncode_add (P : ℕ→ℕ) (x y : ℕ→₀ℤ) :
    radixEncode P (x+y) = radixEncode P x + radixEncode P y := by
  unfold radixEncode
  exact Finsupp.sum_add_index' (fun _=>mul_zero _) (fun _ _ _=>mul_add _ _ _)

def radixHom (P : ℕ→ℕ) : (ℕ →₀ ℤ) →+ ℤ where
  toFun := radixEncode P
  map_zero' := by simp [radixEncode]
  map_add' := radixEncode_add P

/-- Radix choices can enforce arbitrary prescribed positional lower bounds while using
a summable strict no-carry budget. -/
theorem choose_radices (H F : ℕ→ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ b : ℕ→ℕ, ∃ P₀ : ℕ, 0<P₀ ∧
      (∀ i,4*H i+1 < b i) ∧ (∀ i,F i < radixPos b P₀ i) ∧
      (∀ L, (∑ i∈range L, (4*H i:ℝ)/b i) < ε) := by
  classical
  have hChoose : ∀ i : ℕ, ∃ b : ℕ, 4*H i+1 < b ∧ F (i+1)<b ∧
      (4*H i:ℝ)/b < ε*((1/2:ℝ)^(i+2)) := by
    intro i
    have hδ : 0<ε*((1/2:ℝ)^(i+2)) := by positivity
    obtain ⟨B,hB⟩ := exists_nat_gt (max (max (4*H i+1:ℝ) (F (i+1):ℝ))
      ((4*H i:ℝ)/(ε*((1/2:ℝ)^(i+2)))))
    have h1 : (4*H i+1:ℝ)<B := lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_left _ _)) hB
    have h2 : (F (i+1):ℝ)<B := lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_left _ _)) hB
    have h3 := lt_of_le_of_lt (le_max_right _ _) hB
    have hBpos : (0:ℝ)<B := by linarith
    refine ⟨B,by exact_mod_cast h1,by exact_mod_cast h2,?_⟩
    apply (div_lt_iff₀ hBpos).mpr
    have := (div_lt_iff₀ hδ).mp h3
    linarith
  choose b hb using hChoose
  let P₀ := F 0+1
  have hbpos : ∀ i,0<b i := fun i=>by have h:= (hb i).1; omega
  refine ⟨b,P₀,by simp [P₀],fun i=>(hb i).1,?_,?_⟩
  · intro i
    cases i with
    | zero => simp [radixPos,P₀]
    | succ i =>
      rw [radixPos]
      exact ((hb i).2.1).trans_le (Nat.le_mul_of_pos_right _ (radixPos_pos (by simp [P₀]) hbpos i))
  · intro L
    have hs : (∑ i∈range L, (4*H i:ℝ)/b i) ≤
        ∑ i∈range L, ε*((1/2:ℝ)^(i+2)) := sum_le_sum fun i _=>(hb i).2.2.le
    have hgeom : ∑ i∈range L,(1/2:ℝ)^(i+2) = (1-(1/2:ℝ)^L)/2 := by
      clear hs
      induction L with
      | zero => simp
      | succ L ih =>
        rw [sum_range_succ,ih,show L+2=L+1+1 by omega,pow_succ,pow_succ]
        ring
    rw [←mul_sum,hgeom] at hs
    have hh : 0≤(1/2:ℝ)^L := by positivity
    nlinarith

end PTZ.R564R566
