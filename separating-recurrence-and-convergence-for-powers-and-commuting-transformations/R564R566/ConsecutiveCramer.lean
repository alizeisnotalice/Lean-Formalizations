module
public import Mathlib
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Polynomial Matrix
namespace PTZ.R564R566

abbrev IntPoly := Polynomial ℤ

def qInteger (n:ℕ) : IntPoly := ∑i∈range n,X^i

theorem qInteger_mul (n:ℕ) : (X-1)*qInteger n=(X^n-1:IntPoly) := by
  induction n with
  | zero=>simp [qInteger]
  | succ n ih=>rw [qInteger,sum_range_succ,←qInteger,mul_add,ih,pow_succ]; ring

theorem one_add_qInteger (n:ℕ) : 1+(X-1)*qInteger n=(X^n:IntPoly) := by rw [qInteger_mul]; ring

theorem qInteger_eval (n:ℕ) : (qInteger n).eval 1=n := by
  simp [qInteger,Polynomial.eval_finsetSum]

def qMatrix (k:ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) IntPoly := fun i t=>(qInteger t.val)^i.val

def qDet (k:ℕ) : IntPoly := (qMatrix k).det

def qRhs (k:ℕ) (i:Fin (k+1)) : IntPoly := if i.val=1 then 1 else 0

def qCramer (k:ℕ) (t:Fin (k+1)) : IntPoly := Matrix.cramer (qMatrix k) (qRhs k) t

theorem qCramer_row (k:ℕ) (i:Fin (k+1)) :
    (∑t:Fin (k+1),qCramer k t*qInteger t.val ^ i.val)=if i.val=1 then qDet k else 0 := by
  have h := congrFun (Matrix.mulVec_cramer (qMatrix k) (qRhs k)) i
  change (∑t:Fin (k+1),qInteger t.val ^ i.val*qCramer k t)=qDet k * qRhs k i at h
  simp only [qRhs,mul_ite,mul_one,mul_zero] at h
  simp_rw [mul_comm (qCramer k _)]; exact h

theorem qCramer_sum_zero (k:ℕ) : (∑t:Fin (k+1),qCramer k t)=0 := by
  simpa using qCramer_row k (0:Fin (k+1))

theorem qCramer_weighted_eval (k:ℕ) (hk:0<k) :
    (∑ t:Fin (k+1),(t.val:ℤ)*(qCramer k t).eval 1)=(qDet k).eval 1 := by
  have h:=congrArg (Polynomial.eval 1) (qCramer_row k ⟨1,by omega⟩)
  simp only [Fin.val_mk,ite_true,pow_one,Polynomial.eval_finsetSum,Polynomial.eval_mul,qInteger_eval] at h
  simpa only [mul_comm ((_:ℤ))] using h

def vandermondeL (k:ℕ) : ℤ := ∏ i : Fin (k+1), ∏ j ∈ (univ.filter fun j : Fin (k+1) => i < j), ((j.val:ℤ)-i.val)

theorem qDet_eval (k:ℕ) : (qDet k).eval 1=vandermondeL k := by
  have hmap := RingHom.map_det (Polynomial.evalRingHom (1:ℤ)) (qMatrix k)
  have hM : (qMatrix k).map (Polynomial.evalRingHom (1:ℤ)) = (Matrix.vandermonde (fun t:Fin (k+1)=>(t.val:ℤ)))ᵀ := by
    ext i j
    change ((qInteger j.val)^i.val).eval 1 = (j.val:ℤ)^i.val
    rw [Polynomial.eval_pow,qInteger_eval]
  change (qDet k).eval 1 = ((qMatrix k).map (Polynomial.evalRingHom (1:ℤ))).det at hmap
  rw [hmap,hM,Matrix.det_transpose,Matrix.det_vandermonde]
  unfold vandermondeL
  apply prod_congr rfl; intro i hi
  apply prod_congr _ (fun j hj => rfl)
  ext j; simp

theorem vandermondeL_pos (k:ℕ) : 0<vandermondeL k := by
  unfold vandermondeL
  apply prod_pos
  intro i hi
  apply prod_pos
  intro j hj
  have h:= (mem_filter.mp hj).2
  omega

theorem qInteger_power_expand (a t:ℕ) : (X^(a*t):IntPoly)=
    ∑i∈range (a+1), ((X-1)^i)*qInteger t ^ i * C (a.choose i:ℤ) := by
  rw [Nat.mul_comm,pow_mul,←one_add_qInteger t,add_comm 1,add_pow]
  apply sum_congr rfl; intro i hi
  rw [mul_pow,one_pow,mul_one]
  congr 1

theorem qCramer_identity (k a:ℕ) (ha:a≤k) :
    (∑t:Fin (k+1),qCramer k t*X^(a*t.val))=C (a:ℤ)*(X-1)*qDet k := by
  classical
  simp_rw [qInteger_power_expand,mul_sum]
  rw [sum_comm]
  have he : ∀ i∈range (a+1), (∑t:Fin (k+1),qCramer k t*((X-1)^i*qInteger t.val^i*C (a.choose i:ℤ))) =
      if i=1 then (X-1)^i*C (a.choose i:ℤ)*qDet k else 0 := by
    intro i hi
    have hi':i<k+1 := by have h:=mem_range.mp hi; omega
    calc
      _ = (X-1)^i*C (a.choose i:ℤ)*∑t:Fin (k+1),qCramer k t*qInteger t.val^i := by
        rw [mul_sum]; apply sum_congr rfl; intro t ht; ring
      _ = _ := by
        rw [qCramer_row k ⟨i,hi'⟩]
        simp only [Fin.val_mk,mul_ite,mul_zero]
  rw [sum_congr rfl he]
  by_cases ha0:a=0
  · simp [ha0]
  · rw [sum_eq_single 1]
    · simp only [if_pos rfl, pow_one, Nat.choose_one_right]
      ring_nf
      simp
    · intro i hi hn; simp [hn]
    · intro hn; exfalso; apply hn; rw [mem_range]; omega

end PTZ.R564R566
