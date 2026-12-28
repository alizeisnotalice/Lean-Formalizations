module
public import R533.ActualLPOptimization
public import R533.ActualRationalAtoms

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators
noncomputable section

theorem rationalLPGrid_rational {N:ℕ}{z:ℂ}(hz:z∈rationalLPGrid N):
    ∃q:RationalComplex,rcCast q=z:=by
  obtain ⟨j,_,_,e,he,rfl⟩:=hz
  let r:ℚ:=(j:ℚ)/N
  have hR:(r:ℝ)=(j:ℝ)/(N:ℝ):=by unfold r;push_cast;rfl
  have hC:=rcCircle_cast r
  rw[hR] at hC
  rcases he with rfl|rfl
  · exact ⟨rcCircle r,by simpa only[one_mul] using hC⟩
  · refine ⟨rcMul (-1,0) (rcCircle r),?_⟩
    rw[rcCast_mul,hC]
    simp[rcCast]

def realLPCoord (a:Fin 4→ℂ):Fin 4 × Bool→ℝ:=
  fun p=>if p.2 then (a p.1).im else (a p.1).re

def complexLPCoord (x:Fin 4 × Bool→ℝ):Fin 4→ℂ:=
  fun i=>(x (i,false):ℂ)+(x (i,true):ℂ)*Complex.I

theorem realLPCoord_inverse (a:Fin 4→ℂ):complexLPCoord (realLPCoord a)=a:=by
  funext i
  simp[complexLPCoord,realLPCoord,Complex.re_add_im]

theorem complexLPCoord_inverse (x:Fin 4 × Bool→ℝ):realLPCoord (complexLPCoord x)=x:=by
  funext p
  rcases p with ⟨i,b⟩
  cases b <;> simp[complexLPCoord,realLPCoord,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

def realLPRow (q:Fin 4→RationalComplex)(x:Fin 4 × Bool→ℝ):ℝ:=
  ∑i,(((q i).1:ℝ)*x (i,false)-((q i).2:ℝ)*x (i,true))

theorem realLPRow_exact (q:Fin 4→RationalComplex)(a:Fin 4→ℂ):
    (∑i,rcCast (q i)*a i).re=realLPRow q (realLPCoord a):=by
  rw[Complex.re_sum]
  unfold realLPRow
  apply Finset.sum_congr rfl
  intro i _
  simp[rcCast,realLPCoord,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im]

theorem normalized_zpow_rational {A B H:ℕ}(z:ℂ)(q:RationalComplex)(hq:rcCast q=z)(i:Fin 4):
    rcCast (rcPow q ((fourTuple A B H i).toNat))=z^(fourTuple A B H i):=by
  rw[rcCast_pow,hq]
  fin_cases i <;> simp[fourTuple,zpow_natCast]

theorem rationalLP_constraint_row {A B H N:ℕ}{z ω:ℂ}(hz:z∈rationalLPGrid N)(hω:ω∈rationalLPGrid N):
    ∃q:Fin 4→RationalComplex,∀a:Fin 4→ℂ,
      (ω*evalLaurent (fourTuple A B H) a z).re=realLPRow q (realLPCoord a):=by
  obtain ⟨q,hq⟩:=rationalLPGrid_rational hz
  obtain ⟨r,hr⟩:=rationalLPGrid_rational hω
  let R:Fin 4→RationalComplex:=fun i=>rcMul r (rcPow q ((fourTuple A B H i).toNat))
  refine ⟨R,fun a=>?_⟩
  rw[←realLPRow_exact]
  unfold evalLaurent
  rw[Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold R
  rw[rcCast_mul,hr,normalized_zpow_rational z q hq]
  ring

theorem rationalLP_objective_row {N:ℕ}{ξ η:ℂ}(hξ:ξ∈rationalLPGrid N)(hη:η∈rationalLPGrid N):
    ∃q:Fin 4→RationalComplex,∀a:Fin 4→ℂ,
      rationalLPObjective ξ η a=realLPRow q (realLPCoord a):=by
  obtain ⟨q,hq⟩:=rationalLPGrid_rational hξ
  obtain ⟨r,hr⟩:=rationalLPGrid_rational hη
  refine ⟨![(1,0),(1,0),q,r],fun a=>?_⟩
  rw[←realLPRow_exact,Fin.sum_univ_four]
  simp[rationalLPObjective,rcCast]
  rw[←hq,←hr]
  simp[rcCast]

end
end R533.Actual
