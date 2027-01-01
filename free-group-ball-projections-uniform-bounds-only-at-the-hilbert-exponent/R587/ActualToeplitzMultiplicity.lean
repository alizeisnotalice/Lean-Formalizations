module
public import R587.ActualTimeSets
@[expose] public section
noncomputable section
namespace R587
open Finset
open scoped BigOperators

def toeplitzDiag (k:ℕ)(b:ℤ):Finset (Fin k×Fin k):=
  Finset.univ.filter (fun x=>(x.1.val:ℤ)-(x.2.val:ℤ)=b)

theorem toeplitzDiag_card (k:ℕ)(b:ℤ):
    (toeplitzDiag k b).card= (toeplitzMultiplicity k b).toNat:=by
  classical
  let S:=Finset.Ico (max (0:ℤ) (-b)) (min (k:ℤ) ((k:ℤ)-b))
  have hCard:(toeplitzDiag k b).card=S.card:=by
    apply Finset.card_bij (fun x _=>(x.2.val:ℤ))
    · intro x hx
      have he:((x.1.val:ℤ)-(x.2.val:ℤ))=b:=by simpa [toeplitzDiag] using hx
      have h₁:x.1.val<k:=x.1.isLt
      have h₂:x.2.val<k:=x.2.isLt
      simp only [S,mem_Ico,max_le_iff,lt_min_iff]
      omega
    · intro x hx y hy he
      have hx1:((x.1.val:ℤ)-(x.2.val:ℤ))=b:=by simpa [toeplitzDiag] using hx
      have hy1:((y.1.val:ℤ)-(y.2.val:ℤ))=b:=by simpa [toeplitzDiag] using hy
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro j hj
      simp only [S,mem_Ico,max_le_iff,lt_min_iff] at hj
      have hj₀:0≤j:=hj.1.1
      have hi₀:0≤j+b:=by omega
      let x:Fin k×Fin k:=(⟨(j+b).toNat,by omega⟩,⟨j.toNat,by omega⟩)
      refine ⟨x,?_,?_⟩
      · simp only [toeplitzDiag,mem_filter,mem_univ,true_and]
        change (((j+b).toNat:ℤ)-(j.toNat:ℤ))=b
        omega
      · change (j.toNat:ℤ)=j
        omega
  rw [hCard,Int.card_Ico]
  unfold toeplitzMultiplicity
  change (min (k:ℤ) ((k:ℤ)-b)-max 0 (-b)).toNat=(max 0 ((k:ℤ)-|b|)).toNat
  by_cases hb:0≤b
  · rw [abs_of_nonneg hb,min_eq_right (by omega),max_eq_left (by omega)]
    omega
  · rw [abs_of_neg (by omega),min_eq_left (by omega),max_eq_right (by omega)]
    omega

theorem toeplitzDiag_weight {k:ℕ}(hk:0<k)(b:ℤ):
    ((toeplitzDiag k b).card:ℝ)/(k:ℝ)=toeplitzWeight k b:=by
  rw [toeplitzDiag_card,toeplitzWeight]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (toeplitzMultiplicity_nonneg k b)

/-- Exact collector for any function of the integer matrix difference,
including the genuine selector with arbitrary shift. -/
theorem toeplitz_matrix_collect (k:ℕ)(f:ℤ→ℂ):
    (∑ x:Fin k×Fin k,f ((x.1.val:ℤ)-x.2.val))=
      ∑ b ∈ Finset.Icc (-(k:ℤ)) (k:ℤ),((toeplitzDiag k b).card:ℂ)*f b:=by
  classical
  let D:=Finset.Icc (-(k:ℤ)) (k:ℤ)
  let p:Fin k×Fin k→ℤ:=fun x=>(x.1.val:ℤ)-x.2.val
  have hmem:∀x∈(Finset.univ:Finset (Fin k×Fin k)),p x∈D:=by
    intro x hx
    simp only [D,p,mem_Icc]
    have h₁:=x.1.isLt
    have h₂:=x.2.isLt
    omega
  rw [←Finset.sum_fiberwise_of_maps_to hmem]
  apply Finset.sum_congr rfl
  intro b hb
  change (∑ x∈toeplitzDiag k b,f (p x))=((toeplitzDiag k b).card:ℂ)*f b
  calc
    _=∑ x∈toeplitzDiag k b,f b:=by
      apply Finset.sum_congr rfl
      intro x hx
      have he:p x=b:=by simpa [toeplitzDiag,p] using hx
      rw [he]
    _=_:=by simp

theorem toeplitz_kernel_matrix {k:ℕ}(hk:0<k)(r a:ℤ)(z:ℂ):
    (∑ x:Fin k×Fin k,if r+a≤(x.1.val:ℤ)-x.2.val then z^((x.1.val:ℤ)-x.2.val-r) else 0)/(k:ℂ)
      =toeplitzKernel k r a z:=by
  rw [toeplitz_matrix_collect k (fun b=>if r+a≤b then z^(b-r) else 0)]
  unfold toeplitzKernel toeplitzSeries toeplitzTrunc
  have he:(fun b:ℤ=>((if a≤b then toeplitzWeight k (r+b) else 0:ℝ):ℂ)*z^b)=
      (fun b:ℤ=>(if a≤b then (toeplitzWeight k (r+b):ℂ) else 0)*z^b):=by
    funext b
    split_ifs <;> simp
  rw [he]
  rw [←(Equiv.subRight r).tsum_eq (fun b:ℤ=>(if a≤b then (toeplitzWeight k (r+b):ℂ) else 0)*z^b)]
  simp only [Equiv.subRight_apply]
  rw [tsum_eq_sum (s:=Finset.Icc (-(k:ℤ)) (k:ℤ))]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b hb
    rw [show r+(b-r)=b by ring]
    have hW:=toeplitzDiag_weight hk b
    have hWC:((toeplitzDiag k b).card:ℂ)/(k:ℂ)=(toeplitzWeight k b:ℂ):=by simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using congrArg Complex.ofReal hW
    by_cases H:r+a≤b
    · have H':a≤b-r:=by omega
      simp [H,H',←hWC]
      ring
    · have H':¬a≤b-r:=by omega
      simp [H,H']
  · intro b hb
    have hnot: (k:ℤ)≤|b|:=by simp only [mem_Icc,not_and_or,not_le] at hb;rw [le_abs];omega
    rw [show r+(b-r)=b by ring,toeplitzWeight_zero hnot]
    split_ifs <;> simp

end R587
