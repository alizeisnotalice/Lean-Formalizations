module
public import R533.ActualSecondIntervals

@[expose] public section
namespace R533.Actual
open Complex Matrix Finset
open scoped BigOperators
noncomputable section

def secondDet4 (V:Fin 4→Fin 4→ℂ):ℂ:=(V 0 0*V 1 1*V 2 2*V 3 3)-(V 0 0*V 1 1*V 2 3*V 3 2)-(V 0 0*V 1 2*V 2 1*V 3 3)+(V 0 0*V 1 2*V 2 3*V 3 1)+(V 0 0*V 1 3*V 2 1*V 3 2)-(V 0 0*V 1 3*V 2 2*V 3 1)-(V 0 1*V 1 0*V 2 2*V 3 3)+(V 0 1*V 1 0*V 2 3*V 3 2)+(V 0 1*V 1 2*V 2 0*V 3 3)-(V 0 1*V 1 2*V 2 3*V 3 0)-(V 0 1*V 1 3*V 2 0*V 3 2)+(V 0 1*V 1 3*V 2 2*V 3 0)+(V 0 2*V 1 0*V 2 1*V 3 3)-(V 0 2*V 1 0*V 2 3*V 3 1)-(V 0 2*V 1 1*V 2 0*V 3 3)+(V 0 2*V 1 1*V 2 3*V 3 0)+(V 0 2*V 1 3*V 2 0*V 3 1)-(V 0 2*V 1 3*V 2 1*V 3 0)-(V 0 3*V 1 0*V 2 1*V 3 2)+(V 0 3*V 1 0*V 2 2*V 3 1)+(V 0 3*V 1 1*V 2 0*V 3 2)-(V 0 3*V 1 1*V 2 2*V 3 0)-(V 0 3*V 1 2*V 2 0*V 3 1)+(V 0 3*V 1 2*V 2 1*V 3 0)

def secondAdj4 (V:Fin 4→Fin 4→ℂ):Fin 4→Fin 4→ℂ:=![![((V 1 1*V 2 2*V 3 3)-(V 1 1*V 2 3*V 3 2)-(V 1 2*V 2 1*V 3 3)+(V 1 2*V 2 3*V 3 1)+(V 1 3*V 2 1*V 3 2)-(V 1 3*V 2 2*V 3 1)),(-((V 0 1*V 2 2*V 3 3)-(V 0 1*V 2 3*V 3 2)-(V 0 2*V 2 1*V 3 3)+(V 0 2*V 2 3*V 3 1)+(V 0 3*V 2 1*V 3 2)-(V 0 3*V 2 2*V 3 1))),((V 0 1*V 1 2*V 3 3)-(V 0 1*V 1 3*V 3 2)-(V 0 2*V 1 1*V 3 3)+(V 0 2*V 1 3*V 3 1)+(V 0 3*V 1 1*V 3 2)-(V 0 3*V 1 2*V 3 1)),(-((V 0 1*V 1 2*V 2 3)-(V 0 1*V 1 3*V 2 2)-(V 0 2*V 1 1*V 2 3)+(V 0 2*V 1 3*V 2 1)+(V 0 3*V 1 1*V 2 2)-(V 0 3*V 1 2*V 2 1)))],![(-((V 1 0*V 2 2*V 3 3)-(V 1 0*V 2 3*V 3 2)-(V 1 2*V 2 0*V 3 3)+(V 1 2*V 2 3*V 3 0)+(V 1 3*V 2 0*V 3 2)-(V 1 3*V 2 2*V 3 0))),((V 0 0*V 2 2*V 3 3)-(V 0 0*V 2 3*V 3 2)-(V 0 2*V 2 0*V 3 3)+(V 0 2*V 2 3*V 3 0)+(V 0 3*V 2 0*V 3 2)-(V 0 3*V 2 2*V 3 0)),(-((V 0 0*V 1 2*V 3 3)-(V 0 0*V 1 3*V 3 2)-(V 0 2*V 1 0*V 3 3)+(V 0 2*V 1 3*V 3 0)+(V 0 3*V 1 0*V 3 2)-(V 0 3*V 1 2*V 3 0))),((V 0 0*V 1 2*V 2 3)-(V 0 0*V 1 3*V 2 2)-(V 0 2*V 1 0*V 2 3)+(V 0 2*V 1 3*V 2 0)+(V 0 3*V 1 0*V 2 2)-(V 0 3*V 1 2*V 2 0))],![((V 1 0*V 2 1*V 3 3)-(V 1 0*V 2 3*V 3 1)-(V 1 1*V 2 0*V 3 3)+(V 1 1*V 2 3*V 3 0)+(V 1 3*V 2 0*V 3 1)-(V 1 3*V 2 1*V 3 0)),(-((V 0 0*V 2 1*V 3 3)-(V 0 0*V 2 3*V 3 1)-(V 0 1*V 2 0*V 3 3)+(V 0 1*V 2 3*V 3 0)+(V 0 3*V 2 0*V 3 1)-(V 0 3*V 2 1*V 3 0))),((V 0 0*V 1 1*V 3 3)-(V 0 0*V 1 3*V 3 1)-(V 0 1*V 1 0*V 3 3)+(V 0 1*V 1 3*V 3 0)+(V 0 3*V 1 0*V 3 1)-(V 0 3*V 1 1*V 3 0)),(-((V 0 0*V 1 1*V 2 3)-(V 0 0*V 1 3*V 2 1)-(V 0 1*V 1 0*V 2 3)+(V 0 1*V 1 3*V 2 0)+(V 0 3*V 1 0*V 2 1)-(V 0 3*V 1 1*V 2 0)))],![(-((V 1 0*V 2 1*V 3 2)-(V 1 0*V 2 2*V 3 1)-(V 1 1*V 2 0*V 3 2)+(V 1 1*V 2 2*V 3 0)+(V 1 2*V 2 0*V 3 1)-(V 1 2*V 2 1*V 3 0))),((V 0 0*V 2 1*V 3 2)-(V 0 0*V 2 2*V 3 1)-(V 0 1*V 2 0*V 3 2)+(V 0 1*V 2 2*V 3 0)+(V 0 2*V 2 0*V 3 1)-(V 0 2*V 2 1*V 3 0)),(-((V 0 0*V 1 1*V 3 2)-(V 0 0*V 1 2*V 3 1)-(V 0 1*V 1 0*V 3 2)+(V 0 1*V 1 2*V 3 0)+(V 0 2*V 1 0*V 3 1)-(V 0 2*V 1 1*V 3 0))),((V 0 0*V 1 1*V 2 2)-(V 0 0*V 1 2*V 2 1)-(V 0 1*V 1 0*V 2 2)+(V 0 1*V 1 2*V 2 0)+(V 0 2*V 1 0*V 2 1)-(V 0 2*V 1 1*V 2 0))]]

theorem secondDet4_adj_identity (V:Fin 4→Fin 4→ℂ)(i j:Fin 4):
    ∑l,V i l*secondAdj4 V l j=if i=j then secondDet4 V else 0:=by
  fin_cases i <;> fin_cases j <;> simp[Fin.sum_univ_four,secondAdj4,secondDet4] <;> ring

theorem secondAdj4_det_identity (V:Fin 4→Fin 4→ℂ)(i j:Fin 4):
    ∑l,secondAdj4 V i l*V l j=if i=j then secondDet4 V else 0:=by
  fin_cases i <;> fin_cases j <;> simp[Fin.sum_univ_four,secondAdj4,secondDet4] <;> ring

def secondPair (x y:ℝ):ℂ:=(x:ℂ)+(y:ℂ)*Complex.I
theorem secondPair_re (x y:ℝ):(secondPair x y).re=x:=by simp[secondPair]
theorem secondPair_im (x y:ℝ):(secondPair x y).im=y:=by simp[secondPair]
theorem secondPair_normSq(x y:ℝ):Complex.normSq (secondPair x y)=x^2+y^2:=by rw[Complex.normSq_apply,secondPair_re,secondPair_im];ring
end
end R533.Actual
