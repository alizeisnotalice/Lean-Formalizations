module
public import R604.ActualCurveNormalizeColumn
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- A derivative chain under construction. No terminal constancy
or dimension bound is assumed. Both follow from actual derivatives
and the unit pivot values during finite-depth preparation. -/
structure CurveChainPrefix (n:ℕ)(a c:ℝ) where
  b:ℕ
  X:ℕ→ℝ→Ambient n
  w:ℕ→ℝ→ℝ
  pivot:ℕ→Fin n
  sign:ℕ→ℝ
  sign_unit:∀j≤b,|sign j|=1
  pivot_value:∀j≤b,∀t∈Ioo a c,X j t (pivot j)=sign j
  coordinate_bound:∀j≤b,∀t∈Ioo a c,∀i:Fin n,|X j t i|≤1
  weight_pos:∀j<b,∀t∈Ioo a c,0<w j t
  weight_cont:∀j<b,ContinuousOn (w j) (Ioo a c)
  deriv_eq:∀j<b,∀t∈Ioo a c,HasDerivAt (X j) (w j t • X (j+1) t) t

def CurveChainPrefix.finish {n:ℕ}{a c:ℝ}(D:CurveChainPrefix n a c)
    (h:∃V:Ambient n,∀t∈Ioo a c,D.X D.b t=V):FiberChainData n a c where
  b:=D.b
  X:=D.X
  w:=D.w
  pivot:=D.pivot
  sign:=D.sign
  sign_unit:=D.sign_unit
  pivot_value:=D.pivot_value
  coordinate_bound:=D.coordinate_bound
  weight_pos:=D.weight_pos
  weight_cont:=D.weight_cont
  deriv_eq:=D.deriv_eq
  last_constant:=h

def CurveChainPrefix.restrict {n:ℕ}{a c a' c':ℝ}(D:CurveChainPrefix n a c)
    (hI:Ioo a' c'⊆Ioo a c):CurveChainPrefix n a' c' where
  b:=D.b
  X:=D.X
  w:=D.w
  pivot:=D.pivot
  sign:=D.sign
  sign_unit:=D.sign_unit
  pivot_value:=fun j hj t ht=>D.pivot_value j hj t (hI ht)
  coordinate_bound:=fun j hj t ht=>D.coordinate_bound j hj t (hI ht)
  weight_pos:=fun j hj t ht=>D.weight_pos j hj t (hI ht)
  weight_cont:=fun j hj=>(D.weight_cont j hj).mono hI
  deriv_eq:=fun j hj t ht=>D.deriv_eq j hj t (hI ht)

def CurveChainPrefix.initial {n:ℕ}{a c:ℝ}(f:ℝ→Ambient n)(i:Fin n)(σ:ℝ)(hσ:|σ|=1)
    (hP:∀t∈Ioo a c,f t i=σ)(hB:∀t∈Ioo a c,∀j,|f t j|≤1):CurveChainPrefix n a c where
  b:=0
  X:=fun _=>f
  w:=fun _ _=>0
  pivot:=fun _=>i
  sign:=fun _=>σ
  sign_unit:=fun _ _=>hσ
  pivot_value:=fun _ _ t ht=>hP t ht
  coordinate_bound:=fun _ _ t ht=>hB t ht
  weight_pos:=fun _ hj=>by omega
  weight_cont:=fun _ hj=>by omega
  deriv_eq:=fun _ hj=>by omega

/-- Extend the actual chain by one real derivative direction and
one positive continuous weight. Existing columns are unchanged. -/
def CurveChainPrefix.extend {n:ℕ}{a c:ℝ}(D:CurveChainPrefix n a c)
    (Y:ℝ→Ambient n)(w:ℝ→ℝ)(i:Fin n)(σ:ℝ)(hσ:|σ|=1)
    (hP:∀t∈Ioo a c,Y t i=σ)(hB:∀t∈Ioo a c,∀j,|Y t j|≤1)
    (hw:∀t∈Ioo a c,0<w t)(hwC:ContinuousOn w (Ioo a c))
    (hDer:∀t∈Ioo a c,HasDerivAt (D.X D.b) (w t • Y t) t):CurveChainPrefix n a c where
  b:=D.b+1
  X:=fun j=>if j=D.b+1 then Y else D.X j
  w:=fun j=>if j=D.b then w else D.w j
  pivot:=fun j=>if j=D.b+1 then i else D.pivot j
  sign:=fun j=>if j=D.b+1 then σ else D.sign j
  sign_unit:=by
    intro j hj
    split_ifs with h
    · exact hσ
    · exact D.sign_unit _ (by omega)
  pivot_value:=by
    intro j hj t ht
    by_cases h:j=D.b+1
    · simp [h,hP t ht]
    · simp [h,D.pivot_value j (by omega) t ht]
  coordinate_bound:=by
    intro j hj t ht k
    by_cases h:j=D.b+1
    · simp [h,hB t ht k]
    · simp [h,D.coordinate_bound j (by omega) t ht k]
  weight_pos:=by
    intro j hj t ht
    by_cases h:j=D.b
    · simp [h,hw t ht]
    · simp [h,D.weight_pos j (by omega) t ht]
  weight_cont:=by
    intro j hj
    by_cases h:j=D.b
    · simp [h,hwC]
    · simp [h,D.weight_cont j (by omega)]
  deriv_eq:=by
    intro j hj t ht
    by_cases h:j=D.b
    · have hn:D.b≠D.b+1:=by omega
      simpa [h,hn] using hDer t ht
    · have hn:j≠D.b+1:=by omega
      have hn':j+1≠D.b+1:=by omega
      simpa [h,hn,hn'] using D.deriv_eq j (by omega) t ht

theorem CurveChainPrefix.later_zero {n:ℕ}{a c:ℝ}(D:CurveChainPrefix n a c)
    (j k:ℕ)(hjk:j<k)(hk:k≤D.b):
    ∀t∈Ioo a c,D.X k t (D.pivot j)=0:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    have hk':k<D.b:=by omega
    by_cases hEq:k=j
    · subst k
      exact chain_coordinate_zero_of_constant (D.pivot_value j (by omega))
        (D.deriv_eq j (by omega)) (D.weight_pos j (by omega))
    · have hjk':j<k:=by omega
      exact chain_coordinate_zero_of_constant (ih hjk' (by omega))
        (D.deriv_eq k hk') (D.weight_pos k hk')

theorem CurveChainPrefix.pivot_injective {n:ℕ}{a c:ℝ}(D:CurveChainPrefix n a c)
    (hac:a<c):Function.Injective (fun j:Fin (D.b+1)=>D.pivot j.val):=by
  intro j k h
  change D.pivot j.val=D.pivot k.val at h
  apply Fin.ext
  by_contra hn
  let t:ℝ:=(a+c)/2
  have ht:t∈Ioo a c:=⟨by dsimp [t];linarith,by dsimp [t];linarith⟩
  rcases lt_or_gt_of_ne hn with H|H
  · have Hz:=D.later_zero j.val k.val H (by omega) t ht
    rw [h,D.pivot_value k.val (by omega) t ht] at Hz
    have hS:=D.sign_unit k.val (by omega)
    rw [Hz,abs_zero] at hS
    norm_num at hS
  · have Hz:=D.later_zero k.val j.val H (by omega) t ht
    rw [←h,D.pivot_value j.val (by omega) t ht] at Hz
    have hS:=D.sign_unit j.val (by omega)
    rw [Hz,abs_zero] at hS
    norm_num at hS

theorem CurveChainPrefix.length_lt_dim {n:ℕ}{a c:ℝ}(D:CurveChainPrefix n a c)
    (hac:a<c):D.b<n:=by
  have H:=Fintype.card_le_of_injective _ (D.pivot_injective hac)
  simpa only [Fintype.card_fin,Nat.succ_le_iff] using H

theorem actual_curve_zero_derivative_constant {n:ℕ}{a c:ℝ}(X:ℝ→Ambient n)
    (h:∀t∈Ioo a c,HasDerivAt X 0 t):
    ∃V:Ambient n,∀t∈Ioo a c,X t=V:=
  isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo a c).isPreconnected
    (fun t ht=>(h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(h t ht).deriv)

end
end R604
