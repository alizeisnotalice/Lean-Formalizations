module
public import R604.ActualTriangularDifferentialCoefficients

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadFrameInverseDiagonal {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(j:Fin n):MvPolynomial (Fin (n+1)) ℝ:=
  X (Fin.last n)*cadCastSuccPolynomial
    (∏k∈(cadNonfreeCoords e).erase j,cadFullPrefixPolynomial k (cadLastDerivativeAtom (eqn k)))

def cadFrameCoefficient {n:ℕ}(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(j k:Fin n):
    MvPolynomial (Fin (n+1)) ℝ:=
  cadCastSuccPolynomial (MvPolynomial.pderiv k (cadFullPrefixPolynomial j (eqn j)))

def cadTangentFrameStage {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(i:Fin m):
    ℕ→Fin n→MvPolynomial (Fin (n+1)) ℝ
  | 0=>fun _=>0
  | r+1=>fun j=>if j.val=r then
      if j∈Set.range e then (if j=e i then 1 else 0) else
        -cadFrameInverseDiagonal e eqn j * ∑k∈Finset.univ.filter (fun k:Fin n=>k.val < j.val),
          cadFrameCoefficient eqn j k * cadTangentFrameStage e eqn i r k
      else cadTangentFrameStage e eqn i r j

def cadTangentFrame {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(i:Fin m)(j:Fin n):
    MvPolynomial (Fin (n+1)) ℝ:=cadTangentFrameStage e eqn i n j

theorem cadTangentFrameStage_stable {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(i:Fin m)(j:Fin n)(r:ℕ)
    (hr:j.val < r):cadTangentFrameStage e eqn i r j=cadTangentFrameStage e eqn i (j.val+1) j:=by
  induction r with
  | zero=>omega
  | succ r ih=>
    by_cases h:j.val=r
    · rw [h]
    · conv_lhs => rw [cadTangentFrameStage]
      simp only [h,ite_false]
      exact ih (by omega)

theorem cadTangentFrame_exact {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(i:Fin m)(j:Fin n):
    cadTangentFrame e eqn i j=if j∈Set.range e then (if j=e i then 1 else 0) else
      -cadFrameInverseDiagonal e eqn j * ∑k∈Finset.univ.filter (fun k:Fin n=>k.val < j.val),
        cadFrameCoefficient eqn j k * cadTangentFrame e eqn i k:=by
  rw [cadTangentFrame,cadTangentFrameStage_stable e eqn i j n j.isLt]
  conv_lhs => rw [cadTangentFrameStage]
  simp only [ite_true]
  by_cases hj:j∈Set.range e
  all_goals simp only [hj,ite_true,ite_false]
  · congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hK: k.val < j.val:=(Finset.mem_filter.mp hk).2
    rw [cadTangentFrame,cadTangentFrameStage_stable e eqn i k n k.isLt,
      cadTangentFrameStage_stable e eqn i k j.val hK]

theorem cadFrameInverseDiagonal_eval {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(j:Fin n)(z:Ambient (n+1))
    (hj:j∉Set.range e)(hz:z∈cadLiftedCarrier e eqn):
    saEval (cadFrameInverseDiagonal e eqn j) z *
      saEval (MvPolynomial.pderiv j (cadFullPrefixPolynomial j (eqn j))) (parameterBase z)=1:=by
  have hJ:(j∈cadNonfreeCoords e):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  have H:=(cadLiftedCarrier_exact e eqn z).mp hz
  rw [cadPrefix_differential_diagonal]
  unfold cadFrameInverseDiagonal
  change MvPolynomial.eval _ _ * _ = _
  rw [map_mul,MvPolynomial.eval_X]
  change z (Fin.last n) * saEval (cadCastSuccPolynomial _) z * _ = _
  rw [cadCastSuccPolynomial_eval]
  rw [mul_assoc]
  have Hprod:(∏k∈(cadNonfreeCoords e).erase j,cadFullPrefixPolynomial k (cadLastDerivativeAtom (eqn k))) *
      cadFullPrefixPolynomial j (cadLastDerivativeAtom (eqn j))=cadTriangularJacobian e eqn:=by
    unfold cadTriangularJacobian
    exact Finset.prod_erase_mul _ _ hJ
  change z (Fin.last n) * (MvPolynomial.eval _ _ * MvPolynomial.eval _ _) = _
  rw [←map_mul,Hprod]
  exact H.1

end
end R604
