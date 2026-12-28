module
public import R564R566.PathCancellation
public import R564R566.OrderedRaising
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

abbrev SignedPathRow (d k:ℕ) := Σ j:Fin (d+1), Σ t:Fin (k+1),
    {x : Lattice d // x∈(pathCoeff d k j t).coeff.support}

def signedPathWeight {d k:ℕ} (e:SignedPathRow d k) : ℤ :=
    (if e.1.val=0 then 1 else -1)*(pathCoeff d k e.1 e.2.1).coeff e.2.2.val

def signedPathBase {d k:ℕ} (e:SignedPathRow d k) : Lattice d := e.2.2.val

def signedPathStep {d k:ℕ} (e:SignedPathRow d k) : Lattice d :=
    e.2.1.val • pathDirection d e.1

def signedPathLetter {d k:ℕ} (a:ℕ) (e:SignedPathRow d k) : Lattice d :=
    signedPathBase e + a • signedPathStep e

theorem pathCoeff_translate {d k:ℕ} (j:Fin (d+1)) (t:Fin (k+1)) (v:Lattice d) :
    pathCoeff d k j t * pathMonomial v =
      ∑ x ∈ (pathCoeff d k j t).coeff.support,
        AddMonoidAlgebra.single (x+v) ((pathCoeff d k j t).coeff x) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (pathCoeff d k j t)]
  simp [Finsupp.sum,Finset.sum_mul,pathMonomial,AddMonoidAlgebra.single_mul_single]

theorem signedPath_marginal (d k a:ℕ) (ha:a ≤ k) :
    (∑ e : SignedPathRow d k,AddMonoidAlgebra.single (signedPathLetter a e) (signedPathWeight e))=0 := by
  classical
  simp only [Fintype.sum_sigma]
  have h : ∀ (j:Fin (d+1)) (t:Fin (k+1)),
      (∑ x : {x:Lattice d // x∈(pathCoeff d k j t).coeff.support},
        AddMonoidAlgebra.single (signedPathLetter a (⟨j,⟨t,x⟩⟩:SignedPathRow d k))
          (signedPathWeight ⟨j,⟨t,x⟩⟩)) =
        (if j.val=0 then 1 else -1 : ℤ) •
           (pathCoeff d k j t*pathMonomial ((a*t.val) • pathDirection d j)) := by
    intro j t
    rw [pathCoeff_translate,Finset.smul_sum]
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl; intro x hx
    change AddMonoidAlgebra.single (x.val+a • (t.val • pathDirection d j))
       ((if j.val=0 then 1 else -1)*(pathCoeff d k j t).coeff x.val) = _
    rw [smul_smul,AddMonoidAlgebra.smul_single']
  simp_rw [h]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,ite_true,one_zsmul,Fin.val_succ, Nat.succ_ne_zero,ite_false,neg_zsmul,
    one_zsmul,sum_neg_distrib]
  simpa only [sub_eq_add_neg] using path_signed_marginal d k a ha

theorem pathMass_eq_sum {d:ℕ} (P:PathAlgebra d) :
    pathMass d P=∑ x ∈ P.coeff.support,P.coeff x := by
  conv_lhs => rw [←AddMonoidAlgebra.sum_coeff_single P]
  simp [Finsupp.sum,pathMass_single]

theorem signedPath_label_sum {p:ℕ} [Fact p.Prime] (hp:2 < p) (k:ℕ) (hk:0 < k) :
    (∑ e:SignedPathRow (2*p-2) k,(signedPathWeight e:ZMod p) *
        labelQ p (vandermondeL k • signedPathStep e)) =
        (vandermondeL k : ZMod p) ^ ((2*p-2)+2) := by
  classical
  let d := 2*p-2
  have hl : ∀ (j:Fin (d+1)) (t:Fin (k+1)) (x : {x:Lattice d // x∈(pathCoeff d k j t).coeff.support}),
      labelQ p (vandermondeL k • signedPathStep (⟨j,⟨t,x⟩⟩:SignedPathRow d k)) =
        if j.val=0 then (t.val:ZMod p)*(vandermondeL k:ZMod p) else 0 := by
    intro j t x
    change labelQ p (vandermondeL k • (t.val • pathDirection d j))=_
    have ht : vandermondeL k • (t.val • pathDirection d j) =
      ((t.val:ℤ)*vandermondeL k) • pathDirection d j := by
      ext i; simp [zsmul_eq_mul,nsmul_eq_mul]; ring
    rw [ht]
    refine Fin.cases ?_ (fun i=>?_) j
    · simpa [pathDirection,Int.cast_mul] using (direction_diag hp (0:Lattice d) ((t.val:ℤ)*vandermondeL k)).2
    · simpa [pathDirection] using (direction_axis hp (0:Lattice d) ((t.val:ℤ)*vandermondeL k) i).2
  change (∑ e:SignedPathRow d k,(signedPathWeight e:ZMod p)*labelQ p (vandermondeL k • signedPathStep e))=_
  simp only [Fintype.sum_sigma]
  simp_rw [hl]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,mul_zero,sum_const_zero,add_zero,
    signedPathWeight,one_mul]
  have h := congrArg (Int.castRingHom (ZMod p)) (path_diag_label_mass d k hk)
  simp only [map_sum,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast] at h
  rw [←h]
  apply Finset.sum_congr rfl; intro t ht
  rw [pathMass_eq_sum,Int.cast_sum]
  conv_rhs => rw [←Finset.sum_coe_sort]
  rw [mul_sum]
  apply Finset.sum_congr rfl; intro x hx
  ring

end PTZ.R564R566
