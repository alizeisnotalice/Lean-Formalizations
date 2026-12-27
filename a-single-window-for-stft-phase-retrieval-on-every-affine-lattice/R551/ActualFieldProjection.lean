module
public import R551.ActualPrimeField
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section
noncomputable section
namespace R551
open Set
open scoped BigOperators

theorem subfield_coefficient_projection (K : Subfield ℝ) {r : ℝ} (hr : r∉K) :
    ∃ L : ℝ→ₗ[K] K, L r=1 ∧ ∀ x∈K,L x=0 := by
  let M := LinearMap.range (Algebra.linearMap K ℝ)
  have hn : r∉M := by
    rintro ⟨x,hx⟩
    apply hr
    have he : (x:ℝ)=r := hx
    exact he ▸ x.property
  obtain ⟨L,hL,hR⟩ := LinearMap.exists_extend_of_notMem (0 : M→ₗ[K] K) hn (1:K)
  refine ⟨L,hR,fun x hx=>?_⟩
  have hm : x∈M := ⟨⟨x,hx⟩,rfl⟩
  have h := DFunLike.congr_fun hL ⟨x,hm⟩
  exact h

theorem subfield_projection_mul (K : Subfield ℝ) (L : ℝ→ₗ[K]K) (a x : ℝ) (hx : x∈K) :
    L (a*x)=(⟨x,hx⟩:K)*L a := by
  let c : K := ⟨x,hx⟩
  have h : a*x=c • a := by change a*x=x*a; ring
  rw [h,map_smul]
  rfl

/-- A row with one coefficient outside the field cannot satisfy a dependence
unless its outside-field component is in the span of the remaining rows. -/
theorem field_component_in_span {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subfield ℝ) {r : ℝ} (hr : r∉K) (i : ι)
    (v : ι→ν→ℝ) (u w : ν→ℝ)
    (hv : ∀ j≠i,∀ k,v j k∈K) (hu : ∀ k,u k∈K) (hw : ∀ k,w k∈K)
    (hvi : v i=u+r • w) (a : ι→ℝ) (hai : a i≠0)
    (hs : ∑ j,a j • v j=0) :
    w∈Submodule.span ℝ (v '' {j | j≠i}) := by
  classical
  obtain ⟨L,hLr,hL⟩ := subfield_coefficient_projection K hr
  have he : v i=∑ j∈Finset.univ.erase i, (-a j/a i) • v j := by
    have ha : a i • v i + ∑ j∈Finset.univ.erase i,a j • v j=0 := by
      rw [add_comm,Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      exact hs
    ext k
    have hh := congrFun ha k
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.zero_apply] at hh
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,neg_div,neg_mul]
    rw [Finset.sum_neg_distrib]
    have hsum : ∑ j∈Finset.univ.erase i,a j / a i * v j k =
        (∑ j∈Finset.univ.erase i,a j * v j k)/a i := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj; ring
    rw [hsum]
    apply (eq_neg_iff_add_eq_zero).2
    field_simp [hai]
    linarith
  have hW : w=∑ j∈Finset.univ.erase i, ((L (-a j/a i):K):ℝ) • v j := by
    ext k
    have hh := congrArg L (congrFun he k)
    rw [hvi] at hh
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,map_add,map_sum] at hh
    rw [hL _ (hu k),zero_add,subfield_projection_mul K L r (w k) (hw k),hLr,mul_one] at hh
    have hh' := congrArg (fun x:K=>(x:ℝ)) hh
    push_cast at hh'
    rw [hh']
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hmem := hv j (Finset.ne_of_mem_erase hj) k
    rw [subfield_projection_mul K L _ _ hmem]
    push_cast
    ring
  rw [hW]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨j,Finset.ne_of_mem_erase hj,rfl⟩

end R551
