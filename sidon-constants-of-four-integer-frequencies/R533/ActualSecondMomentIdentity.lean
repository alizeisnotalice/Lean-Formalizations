module
public import R533.ActualSecondValueLower

@[expose] public section
namespace R533.Actual
open Real Finset
open scoped BigOperators
noncomputable section

def secondMean (y:ℝ):ℝ:=(8*y^2+5*y-6)/6
def secondMoment₂(y:ℝ):ℝ:=-(secondX y)*secondMean y-secondK y/2
def secondMoment₃(y:ℝ):ℝ:=-(1+secondK y)*secondMean y-secondX y*(1+secondMoment₂ y)
def secondMoment₄(y:ℝ):ℝ:= -1-secondX y*secondMean y-secondK y*secondMoment₂ y-secondX y*secondMoment₃ y
def secondMoment(y:ℝ):ℕ→ℝ
  | 0=>1
  | 1=>secondMean y
  | 2=>secondMoment₂ y
  | 3=>secondMoment₃ y
  | 4=>secondMoment₄ y
  | _=>0

def secondPCoeff(y:ℝ):Fin 4→ℝ:=![1,2*secondX y,-secondW y,-y]

def secondFreq:Fin 4→ℕ:=![0,1,2,4]
def secondSigns:Fin 4→ℝ:=![1,1,-1,-1]

theorem second_moment_identity_0(y:ℝ)(hy:secondCubic y=0):
    secondMass y*(∑j,secondPCoeff y j*secondMoment y ((secondFreq 0:ℤ)-(secondFreq j:ℤ)).natAbs)=secondQ y*secondSigns 0:=by
  unfold secondCubic at hy
  norm_num[Fin.sum_univ_four,secondPCoeff,secondFreq,secondSigns,secondMoment,secondMoment₂,secondMoment₃,secondMoment₄,
    secondMean,secondMass,secondQ,secondX,secondW,secondK]
  linear_combination ((-782/1:ℝ)*y^0+(3566/3:ℝ)*y^1+(6830/3:ℝ)*y^2+(1172/1:ℝ)*y^3+(-6296/1:ℝ)*y^4+(-20362/3:ℝ)*y^5+(11504/3:ℝ)*y^6+(18560/3:ℝ)*y^7+(5120/3:ℝ)*y^8)*hy

theorem second_moment_identity_1(y:ℝ)(hy:secondCubic y=0):
    secondMass y*(∑j,secondPCoeff y j*secondMoment y ((secondFreq 1:ℤ)-(secondFreq j:ℤ)).natAbs)=secondQ y*secondSigns 1:=by
  unfold secondCubic at hy
  norm_num[Fin.sum_univ_four,secondPCoeff,secondFreq,secondSigns,secondMoment,secondMoment₂,secondMoment₃,secondMoment₄,
    secondMean,secondMass,secondQ,secondX,secondW,secondK]
  linear_combination ((82/1:ℝ)*y^0+(-178/3:ℝ)*y^1+(44/3:ℝ)*y^2+(282/1:ℝ)*y^3+(-778/3:ℝ)*y^4+(-1760/3:ℝ)*y^5+(-640/3:ℝ)*y^6)*hy

theorem second_moment_identity_2(y:ℝ)(hy:secondCubic y=0):
    secondMass y*(∑j,secondPCoeff y j*secondMoment y ((secondFreq 2:ℤ)-(secondFreq j:ℤ)).natAbs)=secondQ y*secondSigns 2:=by
  unfold secondCubic at hy
  norm_num[Fin.sum_univ_four,secondPCoeff,secondFreq,secondSigns,secondMoment,secondMoment₂,secondMoment₃,secondMoment₄,
    secondMean,secondMass,secondQ,secondX,secondW,secondK]
  linear_combination ((-178/1:ℝ)*y^0+(322/3:ℝ)*y^1+(658/3:ℝ)*y^2+(230/3:ℝ)*y^3+(80/3:ℝ)*y^4)*hy

theorem second_moment_identity_3(y:ℝ)(hy:secondCubic y=0):
    secondMass y*(∑j,secondPCoeff y j*secondMoment y ((secondFreq 3:ℤ)-(secondFreq j:ℤ)).natAbs)=secondQ y*secondSigns 3:=by
  unfold secondCubic at hy
  norm_num[Fin.sum_univ_four,secondPCoeff,secondFreq,secondSigns,secondMoment,secondMoment₂,secondMoment₃,secondMoment₄,
    secondMean,secondMass,secondQ,secondX,secondW,secondK]
  linear_combination ((110/1:ℝ)*y^0+(1346/3:ℝ)*y^1+(-172/1:ℝ)*y^2+(-11650/3:ℝ)*y^3+(-6242/3:ℝ)*y^4+(5648/1:ℝ)*y^5+(18560/3:ℝ)*y^6+(5120/3:ℝ)*y^7)*hy

theorem second_moment_identity(y:ℝ)(hy:secondCubic y=0)(i:Fin 4):
    secondMass y*(∑j,secondPCoeff y j*secondMoment y ((secondFreq i:ℤ)-(secondFreq j:ℤ)).natAbs)=secondQ y*secondSigns i:=by
  fin_cases i
  · exact second_moment_identity_0 y hy
  · exact second_moment_identity_1 y hy
  · exact second_moment_identity_2 y hy
  · exact second_moment_identity_3 y hy
end
end R533.Actual
