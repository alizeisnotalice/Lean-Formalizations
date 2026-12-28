module
public import R572.ActualFreeInterpolation
public import Mathlib.Analysis.LocallyConvex.Separation
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def freeBox {n:ℕ} (A:Finset (Cube n)) (a:ℝ) : Set (Cube n→ℝ) :=
  Set.pi Set.univ (fun x=>if x∈A then Icc (-a) a else {0})

theorem freeBox_mem {n:ℕ} (A:Finset (Cube n)) (a:ℝ) (u:Cube n→ℝ) :
    u∈freeBox A a ↔ (∀x∈A,|u x|≤a) ∧ (∀x∉A,u x=0) := by
  unfold freeBox
  constructor
  · intro h
    constructor
    · intro x hx
      have h':=h x (Set.mem_univ x)
      simp only [if_pos hx,Set.mem_Icc] at h'
      exact abs_le.mpr h'
    · intro x hx
      have h':=h x (Set.mem_univ x)
      simpa only [if_neg hx,Set.mem_singleton_iff] using h'
  · rintro ⟨h1,h2⟩ x _
    change u x∈(if x∈A then Icc (-a) a else {0})
    by_cases hx:x∈A
    · rw [if_pos hx];exact abs_le.mp (h1 x hx)
    · rw [if_neg hx];exact h2 x hx

theorem freeBox_compact {n:ℕ} (A:Finset (Cube n)) (a:ℝ) : IsCompact (freeBox A a) := by
  unfold freeBox
  apply isCompact_univ_pi
  intro x;split_ifs
  · exact isCompact_Icc
  · exact isCompact_singleton

theorem freeBox_convex {n:ℕ} (A:Finset (Cube n)) (a:ℝ) : Convex ℝ (freeBox A a) := by
  unfold freeBox
  apply convex_pi
  intro x _;split_ifs
  · exact convex_Icc _ _
  · exact convex_singleton _

def projectMap (n d:ℕ) : (Cube n→ℝ) →ₗ[ℝ] (Cube n→ℝ) where
  toFun:=project d
  map_add':=project_add
  map_smul':=project_smul

theorem projectMap_continuous (n d:ℕ) : Continuous (projectMap n d) := by
  exact (projectMap n d).continuous_of_finiteDimensional

theorem project_low_sum {n d:ℕ} (f:Cube n→ℝ) :
    project d f=∑ S∈lowIndex n d,coeff f S • walsh S := by
  funext x
  unfold project lowIndex
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_filter]

def functionalPolynomial {n:ℕ} (d:ℕ) (l:(Cube n→ℝ)→L[ℝ]ℝ) : Cube n→ℝ :=
  ∑ S∈lowIndex n d,l (walsh S) • walsh S

theorem functionalPolynomial_degree {n d:ℕ} (l:(Cube n→ℝ)→L[ℝ]ℝ) :
    degreeLE d (functionalPolynomial d l) := by
  unfold functionalPolynomial
  have he:(∑ S∈lowIndex n d,l (walsh S) • walsh S)=
      fun x=>∑ S∈lowIndex n d,l (walsh S)*walsh S x := by funext x;simp
  rw [he]
  apply degree_sum
  intro S hS
  exact degree_smul _ (degree_mono (Finset.mem_filter.mp hS).2 (degree_walsh S))

theorem functionalPolynomial_pair {n d:ℕ} (l:(Cube n→ℝ)→L[ℝ]ℝ) (f:Cube n→ℝ) :
    l (project d f)=cubeMean (fun x=>f x*functionalPolynomial d l x) := by
  rw [project_low_sum,map_sum]
  simp_rw [map_smul,smul_eq_mul]
  unfold functionalPolynomial
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have he:(fun x=>f x*(l (walsh S)*walsh S x))=fun x=>l (walsh S)*(f x*walsh S x) := by funext x;ring
  rw [he,mean_smul]
  unfold coeff;ring

def supportVector {n:ℕ} (A:Finset (Cube n)) (a:ℝ) (f:Cube n→ℝ) (x:Cube n) : ℝ :=
  if x∈A then if 0≤f x then a else -a else 0

theorem supportVector_mem {n:ℕ} (A:Finset (Cube n)) {a:ℝ} (ha:0≤a) (f:Cube n→ℝ) :
    supportVector A a f∈freeBox A a := by
  rw [freeBox_mem]
  constructor
  · intro x hx;unfold supportVector
    rw [if_pos hx];split_ifs <;> simp [abs_of_nonneg ha]
  · intro x hx;simp [supportVector,hx]

theorem supportVector_pair {n:ℕ} (A:Finset (Cube n)) (a:ℝ) (f:Cube n→ℝ) :
    cubeMean (fun x=>supportVector A a f x*f x)=a*freeL1 A f := by
  unfold freeL1
  rw [←mean_smul]
  congr 1;funext x
  by_cases hx:x∈A
  · by_cases hh:0≤f x
    · simp [supportVector,mask,hx,hh,abs_of_nonneg hh]
    · have hp:f x≤0:=le_of_not_ge hh
      simp [supportVector,mask,hx,hh,abs_of_nonpos hp]
  · simp [supportVector,mask,hx]

theorem convex_projection_ball {n d:ℕ} (A:Finset (Cube n)) {a s:ℝ} (ha:0<a) (hs:0<s)
    (hE:∀f:Cube n→ℝ,degreeLE d f→s/512*cubeMean (fun x=>f x^2)≤freeEnergy A f)
    (v:Cube n→ℝ) (hv:degreeLE d v)
    (hNorm:cubeL2 v≤a*((s/512)*Real.sqrt (s/512)/(3:ℝ)^d)) :
    ∃u:Cube n→ℝ,u∈freeBox A a ∧ project d u=v := by
  let S:=projectMap n d '' freeBox A a
  have hS:Convex ℝ S:=(freeBox_convex A a).linear_image (projectMap n d)
  have hSc:IsClosed S:=((freeBox_compact A a).image (projectMap_continuous n d)).isClosed
  by_contra! h
  have hNot:v∉S := by rintro ⟨u,hu,he⟩;exact h u hu he
  obtain ⟨l,r,hl,hr⟩:=geometric_hahn_banach_closed_point hS hSc hNot
  let P:=functionalPolynomial d l
  have hP:=functionalPolynomial_degree (d:=d) l
  let u:=supportVector A a P
  have hu:u∈freeBox A a:=supportVector_mem A ha.le P
  have hh:l (project d u)<l v:=(hl _ ⟨u,hu,rfl⟩).trans hr
  rw [functionalPolynomial_pair] at hh
  have hV:l v=cubeMean (fun x=>v x*P x) := by
    have he:=functionalPolynomial_pair (d:=d) l v
    rwa [hv] at he
  rw [hV] at hh
  change cubeMean (fun x=>supportVector A a P x*P x)<cubeMean (fun x=>v x*P x) at hh
  rw [supportVector_pair] at hh
  have hDef:=freeL1_quantitative A hs hE P hP
  have h1:=mul_le_mul_of_nonneg_left hDef ha.le
  have h2:=cube_mean_cauchy_schwarz v P
  change cubeMean (fun x=>v x*P x)≤cubeL2 v*cubeL2 P at h2
  have h3:=mul_le_mul_of_nonneg_right hNorm (cubeL2_nonneg P)
  nlinarith only [hh,h1,h2,h3]

end R572
