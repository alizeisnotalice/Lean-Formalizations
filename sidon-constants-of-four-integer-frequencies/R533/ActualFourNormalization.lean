module
public import R533.ActualClassificationEquality
public import R533.ActualSidonTransform

@[expose] public section
namespace R533.Actual
open Finset Set Real
open scoped BigOperators
noncomputable section

theorem sidonConstant_affine_reindex {m:ℕ}(n:Fin m→ℤ)(e:Fin m≃Fin m)(d r:ℤ)(hd:d≠0):
    sidonConstant (fun i=>d*n (e i)+r)=sidonConstant n:=by
  rw[←complexSign_constant_eq_sidon,←complexSign_constant_eq_sidon n]
  change signOperatorConstant (fun i=>d*(n∘e) i+r) complexSign=_
  rw[signOperatorConstant_shift,signOperatorConstant_scale _ hd,signOperatorConstant_reindex]

theorem repeatedDifference_reindex_iff {m:ℕ}(n:Fin m→ℤ)(e:Fin m≃Fin m):
    repeatedDifference (n∘e)↔repeatedDifference n:=by
  constructor
  · rintro ⟨i,j,p,q,h1,h2,h3,h4⟩
    exact ⟨e i,e j,e p,e q,h1,h2,h3,h4.imp (fun h=>e.injective.ne h) (fun h=>e.injective.ne h)⟩
  · rintro ⟨i,j,p,q,h1,h2,h3,h4⟩
    refine ⟨e.symm i,e.symm j,e.symm p,e.symm q,?_,?_,?_,?_⟩
    · simpa [Function.comp_def]
    · simpa [Function.comp_def]
    · simpa [Function.comp_def]
    · exact h4.imp (fun h=>e.symm.injective.ne h) (fun h=>e.symm.injective.ne h)

theorem repeatedDifference_affine_iff {m:ℕ}(n:Fin m→ℤ)(d r:ℤ)(hd:d≠0):
    repeatedDifference (fun i=>d*n i+r)↔repeatedDifference n:=by
  by_cases h:0<d
  · constructor
    · rintro ⟨i,j,p,q,h1,h2,h3,h4⟩
      have h1':n i<n j:=by nlinarith
      have h2':n p<n q:=by nlinarith
      have h3':d*(n j-n i)=d*(n q-n p):=by linarith only [h3]
      exact ⟨i,j,p,q,h1',h2',mul_left_cancel₀ hd h3',h4⟩
    · rintro ⟨i,j,p,q,h1,h2,h3,h4⟩
      refine ⟨i,j,p,q,?_,?_,?_,h4⟩
      · nlinarith [mul_lt_mul_of_pos_left h1 h]
      · nlinarith [mul_lt_mul_of_pos_left h2 h]
      · nlinarith [congrArg (fun x=>d*x) h3]
  · have hneg:d<0:=lt_of_le_of_ne (le_of_not_gt h) hd
    constructor
    · rintro ⟨i,j,p,q,h1,h2,h3,h4⟩
      have h1':n j<n i:=by nlinarith
      have h2':n q<n p:=by nlinarith
      have h3':d*(n i-n j)=d*(n p-n q):=by linarith only [h3]
      exact ⟨j,i,q,p,h1',h2',mul_left_cancel₀ hd h3',h4.symm⟩
    · rintro ⟨i,j,p,q,h1,h2,h3,h4⟩
      refine ⟨j,i,q,p,?_,?_,?_,h4.symm⟩
      · nlinarith [mul_lt_mul_of_neg_left h1 hneg]
      · nlinarith [mul_lt_mul_of_neg_left h2 hneg]
      · nlinarith [congrArg (fun x=>d*x) h3]

theorem gcd_triple_reflect {A B H:ℕ}(hA:A≤H)(hB:B≤H):
    Nat.gcd (H-B) (Nat.gcd (H-A) H)=Nat.gcd A (Nat.gcd B H):=by
  apply Nat.dvd_antisymm
  · let g:=Nat.gcd (H-B) (Nat.gcd (H-A) H)
    have h1:g∣H-B:=Nat.gcd_dvd_left _ _
    have hh:g∣H:=(Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    have h2:g∣H-A:=(Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have ha:g∣A:=by
      have h:=Nat.dvd_sub hh h2
      rwa[show H-(H-A)=A by omega] at h
    have hb:g∣B:=by
      have h:=Nat.dvd_sub hh h1
      rwa[show H-(H-B)=B by omega] at h
    exact Nat.dvd_gcd ha (Nat.dvd_gcd hb hh)
  · let g:=Nat.gcd A (Nat.gcd B H)
    have ha:g∣A:=Nat.gcd_dvd_left _ _
    have hb:g∣B:=(Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have hh:g∣H:=(Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd (Nat.dvd_sub hh hb) (Nat.dvd_gcd (Nat.dvd_sub hh ha) hh)

theorem four_frequency_normalize (n:Fin 4→ℤ)(hn:Function.Injective n):
    ∃A B H:ℕ,normalizedTuple A B H∧∃e:Fin 4≃Fin 4,∃d r:ℤ,d≠0∧
      n∘e=(fun i=>d*fourTuple A B H i+r):=by
  obtain ⟨e,he⟩:=sorted_frequency_permutation n hn
  let N:=n∘e
  let a:ℕ:=(N 1-N 0).toNat
  let b:ℕ:=(N 2-N 0).toNat
  let h:ℕ:=(N 3-N 0).toNat
  have h01:N 0<N 1:=he (by decide)
  have h12:N 1<N 2:=he (by decide)
  have h23:N 2<N 3:=he (by decide)
  have ha:0<a:=by dsimp[a];omega
  have hab:a<b:=by dsimp[a,b];omega
  have hbh:b<h:=by dsimp[b,h];omega
  let g:=Nat.gcd a (Nat.gcd b h)
  have hg:0<g:=Nat.gcd_pos_of_pos_left _ ha
  let A:=a/g
  let B:=b/g
  let H:=h/g
  have hA:g*A=a:=Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hB:g*B=b:=Nat.mul_div_cancel' ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hH:g*H=h:=Nat.mul_div_cancel' ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hAp:0<A:=by
    apply Nat.pos_of_ne_zero
    intro hZ
    rw[hZ,mul_zero] at hA
    omega
  have hAB:A<B:=by by_contra! H;have z:=Nat.mul_le_mul_left g H;omega
  have hBH:B<H:=by by_contra! H;have z:=Nat.mul_le_mul_left g H;omega
  have hG:Nat.gcd A (Nat.gcd B H)=1:=by
    have hh:g*Nat.gcd A (Nat.gcd B H)=g:=by
      rw[←Nat.gcd_mul_left,←Nat.gcd_mul_left,hA,hB,hH]
    exact Nat.eq_of_mul_eq_mul_left hg (hh.trans (Nat.mul_one g).symm)
  have hN:N=(fun i=>(g:ℤ)*fourTuple A B H i+N 0):=by
    funext i
    have hA':(g:ℤ)*(A:ℤ)=N 1-N 0:=by
      rw[←Int.natCast_mul,hA];dsimp[a];omega
    have hB':(g:ℤ)*(B:ℤ)=N 2-N 0:=by
      rw[←Int.natCast_mul,hB];dsimp[b];omega
    have hH':(g:ℤ)*(H:ℤ)=N 3-N 0:=by
      rw[←Int.natCast_mul,hH];dsimp[h];omega
    fin_cases i <;> simp [fourTuple] <;> omega
  by_cases hCompare:A+B≤H
  · exact ⟨A,B,H,⟨hAp,hAB,hBH,hG,hCompare⟩,e,g,N 0,by exact_mod_cast hg.ne',hN⟩
  · refine ⟨H-B,H-A,H,⟨by omega,by omega,by omega,?_,by omega⟩,
      Fin.revPerm.trans e,-(g:ℤ),N 3,by exact neg_ne_zero.mpr (by exact_mod_cast hg.ne'),?_⟩
    · rw[gcd_triple_reflect (by omega) (by omega),hG]
    · funext i
      change N i.rev=-(g:ℤ)*fourTuple (H-B) (H-A) H i+N 3
      have h3:N 3=(g:ℤ)*(H:ℤ)+N 0:=by simpa[fourTuple] using congrFun hN 3
      have hi:=congrFun hN i.rev
      rw[h3,hi]
      fin_cases i <;> norm_num[Fin.rev,fourTuple,Int.ofNat_sub (by omega : B≤H),Int.ofNat_sub (by omega : A≤H)] <;> ring

/-- The normalized theorem covers every injectively indexed four-element
integer set, not just already normalized tuples. -/
theorem actual_four_universal_normalization (n:Fin 4→ℤ)(hn:Function.Injective n):
    ∃A B H:ℕ,normalizedTuple A B H∧
      sidonConstant n=sidonConstant (fourTuple A B H)∧
      (repeatedDifference n↔repeatedDifference (fourTuple A B H)):=by
  obtain ⟨A,B,H,hN,e,d,r,hd,he⟩:=four_frequency_normalize n hn
  refine ⟨A,B,H,hN,?_,?_⟩
  · have h1:=sidonConstant_affine_reindex n e 1 0 (by decide)
    have h2:=sidonConstant_affine_reindex (fourTuple A B H) (Equiv.refl _) d r hd
    have h1':sidonConstant (n∘e)=sidonConstant n:=by simpa [Function.comp_def] using h1
    have h2':sidonConstant (n∘e)=sidonConstant (fourTuple A B H):=by
      rw[he]
      exact h2
    exact h1'.symm.trans h2' 
  · rw[←repeatedDifference_reindex_iff n e,he,repeatedDifference_affine_iff _ _ _ hd]

end
end R533.Actual
