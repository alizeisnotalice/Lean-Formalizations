module
public import R572.ActualMomentEquivalence
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def fractionalSet {n:ℕ} (A:Finset (Cube n)) (H:Cube n→ℝ) : Finset (Cube n) :=
  A.filter (fun x=>0<H x ∧ H x<1)

def fractionalMomentMap {n d:ℕ} (J:Finset (Cube n)) :
    (↥J→ℝ) →ₗ[ℝ] (↥(lowIndex n d)→ℝ) where
  toFun u S:=∑ x:↥J,u x*monomial S.val x.val
  map_add' f g:=by
    funext S
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c f:=by
    funext S
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro x _;ring

theorem fractionalMomentMap_not_injective {n d:ℕ} {J:Finset (Cube n)} (h:(lowIndex n d).card<J.card) :
    ¬Function.Injective (fractionalMomentMap (d:=d) J) := by
  intro hInj
  have hD:=LinearMap.finrank_le_finrank_of_injective hInj
  simp only [Module.finrank_pi,Fintype.card_coe] at hD
  omega

def extendFractional {n:ℕ} (J:Finset (Cube n)) (z:↥J→ℝ) (x:Cube n) : ℝ :=
  if hx:x∈J then z ⟨x,hx⟩ else 0

theorem extendFractional_in {n:ℕ} {J:Finset (Cube n)} (z:↥J→ℝ) (x:↥J) :
    extendFractional J z x.val=z x := by unfold extendFractional;rw [dif_pos x.property]

theorem extendFractional_out {n:ℕ} {J:Finset (Cube n)} (z:↥J→ℝ) {x:Cube n} (hx:x∉J) :
    extendFractional J z x=0 := by unfold extendFractional;rw [dif_neg hx]

theorem extendFractional_moment {n d:ℕ} (J:Finset (Cube n)) (z:↥J→ℝ) (S:↥(lowIndex n d)) :
    moment (extendFractional J z) S.val=fractionalMomentMap (d:=d) J z S := by
  unfold moment fractionalMomentMap
  change (∑ x:Cube n,extendFractional J z x*monomial S.val x)=∑ x:↥J,z x*monomial S.val x.val
  have he : (∑ x∈J,extendFractional J z x*monomial S.val x) =
        ∑ x:Cube n,extendFractional J z x*monomial S.val x := by
    apply Finset.sum_subset (Finset.subset_univ J)
    intro x hx hnx
    rw [extendFractional_out z hnx,zero_mul]
  rw [←he,←Finset.sum_attach]
  simp only [extendFractional_in]
  rfl

theorem fractional_null_vector {n d:ℕ} (J:Finset (Cube n)) (h:(lowIndex n d).card<J.card) :
    ∃ z:Cube n→ℝ,(∃x∈J,z x≠0) ∧ (∀x∉J,z x=0) ∧
      ∀ S:Finset (Fin n),S.card≤d→moment z S=0 := by
  have hn:=fractionalMomentMap_not_injective h
  obtain ⟨u,v,he,hn⟩:=Function.not_injective_iff.mp hn
  let z:=u-v
  have hZ:z≠0:=sub_ne_zero.mpr hn
  have hL:fractionalMomentMap (d:=d) J z=0:=by unfold z;rw [map_sub,he,sub_self]
  refine ⟨extendFractional J z,?_,fun x hx=>extendFractional_out z hx,?_⟩
  · have he:∃x:↥J,z x≠0:=by by_contra! H;apply hZ;funext x;exact H x
    obtain ⟨x,hx⟩:=he
    exact ⟨x.val,x.property,by rwa [extendFractional_in]⟩
  · intro S hS
    let T:↥(lowIndex n d):=⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩⟩
    have h:=extendFractional_moment J z T
    rw [hL] at h
    exact h

theorem moment_add_smul {n:ℕ} (H z:Cube n→ℝ) (t:ℝ) (S:Finset (Fin n)) :
    moment (fun x=>H x+t*z x) S=moment H S+t*moment z S := by
  unfold moment
  simp_rw [add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl;intro x _;ring

end R572
