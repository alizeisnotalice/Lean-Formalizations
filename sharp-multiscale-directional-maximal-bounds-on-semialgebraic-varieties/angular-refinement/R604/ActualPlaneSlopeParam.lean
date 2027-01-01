module
public import R604.ActualGraphProjectionRelation
public import R604.ActualCoordinateInteriorDescend
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def actualSlopeCube (k:ℕ):Set (Ambient k):={z|∀i:Fin k,|z i|<1}

theorem actualSlopeCube_open (k:ℕ):IsOpen (actualSlopeCube k):=by
  have H:actualSlopeCube k=⋂i:Fin k,{z:Ambient k| |z i|<1}:=by ext z; simp [actualSlopeCube]
  rw [H]
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt ((ambientCoordCLM i).continuous.abs) continuous_const)

theorem actualSlopeCube_nonempty (k:ℕ):(actualSlopeCube k).Nonempty:=⟨0,by simp [actualSlopeCube]⟩

def actualSlopeMatrix {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)(z:Ambient k):
    Matrix (Fin n) (Fin d) ℝ:=
  fun i j=>if i=e j then 1 else if h:∃l:Fin k,s l=(j,i) then z (Classical.choose h) else 0

theorem actualSlopeMatrix_pivot {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i)(z:Ambient k):
    (actualSlopeMatrix e s z).submatrix e id=1:=by
  ext i j
  change (if e i=e j then 1 else if h:∃l:Fin k,s l=(j,e i) then z (Classical.choose h) else 0)=_
  by_cases hij:i=j
  · subst j
    simp [Matrix.one_apply]
  · have hNE:e i≠e j:=fun h=>hij (e.injective h)
    have hN:¬∃l:Fin k,s l=(j,e i):=by
      rintro ⟨l,h⟩
      exact hs l i (congrArg Prod.snd h)
    simp [hNE,hN,Matrix.one_apply,hij]

theorem actualSlopeMatrix_bound {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    {z:Ambient k}(hz:z∈actualSlopeCube k):∀i j,|actualSlopeMatrix e s z i j|≤1:=by
  intro i j
  unfold actualSlopeMatrix
  split
  · simp
  · split
    · exact (hz _).le
    · simp

theorem actualSlopeMatrix_coord {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i)(z:Ambient k)(l:Fin k):
    actualSlopeMatrix e s z (s l).2 (s l).1=z l:=by
  unfold actualSlopeMatrix
  rw [if_neg (hs l (s l).1)]
  have h:∃a:Fin k,s a=((s l).1,(s l).2):=⟨l,(Prod.eta _).symm⟩
  rw [dif_pos h]
  have H:s (Classical.choose h)=s l:=(Classical.choose_spec h).trans (Prod.eta _)
  rw [s.injective H]

theorem actualSlopeMatrix_injective {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i):Function.Injective (actualSlopeMatrix e s):=by
  intro z w h
  ext l
  exact (actualSlopeMatrix_coord e s hs z l).symm.trans
    ((congrFun (congrFun h (s l).2) (s l).1).trans (actualSlopeMatrix_coord e s hs w l))

end
end R604
