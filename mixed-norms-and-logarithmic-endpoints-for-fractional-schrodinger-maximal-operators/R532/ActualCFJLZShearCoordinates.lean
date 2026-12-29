module
public import R532.ActualCFJLZLocalizedReceiver

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def planePair (x y:ℝ):Plane:=WithLp.toLp 2 ![x,y]

@[simp] theorem planePair_zero (x y:ℝ):planePair x y 0=x:=rfl
@[simp] theorem planePair_one (x y:ℝ):planePair x y 1=y:=rfl

/-- Physical shear followed by anisotropic scaling, as an actual linear
equivalence of the Euclidean plane. -/
def upperShear (v p q:ℝ)(hp:p ≠ 0)(hq:q ≠ 0):Plane≃L[ℝ]Plane:=by
  let e:Plane≃ₗ[ℝ]Plane:=
    { toFun:=fun x=>planePair ((x 0+v*x 1)/p) (x 1/q)
      invFun:=fun y=>planePair (p*y 0-v*q*y 1) (q*y 1)
      left_inv:=by
        intro x
        ext i
        fin_cases i <;> simp [hp,hq] <;> field_simp <;> ring
      right_inv:=by
        intro x
        ext i
        fin_cases i <;> simp [hp,hq] <;> field_simp <;> ring
      map_add':=by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul':=by
        intro a x
        ext i
        fin_cases i <;> simp <;> ring }
  exact e.toContinuousLinearEquiv

@[simp] theorem upperShear_apply_zero (v p q:ℝ)(hp:p ≠ 0)(hq:q ≠ 0)(x:Plane):
    upperShear v p q hp hq x 0=(x 0+v*x 1)/p:=rfl

@[simp] theorem upperShear_apply_one (v p q:ℝ)(hp:p ≠ 0)(hq:q ≠ 0)(x:Plane):
    upperShear v p q hp hq x 1=x 1/q:=rfl

/-- Forward frequency normalization inverse (maps normalized coordinates
to original, uncentered frequency differences). Curvature may have either sign. -/
def lowerShear (v p q:ℝ)(hp:p ≠ 0)(hq:q ≠ 0):Plane≃L[ℝ]Plane:=by
  let e:Plane≃ₗ[ℝ]Plane:=
    { toFun:=fun x=>planePair (p*x 0) (v*p*x 0+q*x 1)
      invFun:=fun y=>planePair (y 0/p) ((y 1-v*y 0)/q)
      left_inv:=by
        intro x
        ext i
        fin_cases i <;> simp [hp,hq] <;> field_simp <;> ring
      right_inv:=by
        intro x
        ext i
        fin_cases i <;> simp [hp,hq] <;> field_simp <;> ring
      map_add':=by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul':=by
        intro a x
        ext i
        fin_cases i <;> simp <;> ring }
  exact e.toContinuousLinearEquiv

@[simp] theorem lowerShear_apply_zero (v p q:ℝ)(hp:p ≠ 0)(hq:q ≠ 0)(x:Plane):
    lowerShear v p q hp hq x 0=p*x 0:=rfl

@[simp] theorem lowerShear_apply_one (v p q:ℝ)(hp:p ≠ 0)(hq:q ≠ 0)(x:Plane):
    lowerShear v p q hp hq x 1=v*p*x 0+q*x 1:=rfl

/-- Literal D_I from CFJLZ (2.23). -/
def shearDistance (v A:ℝ)(z:Plane):ℝ:=|z 0+v*z 1|+|z 1|/A

theorem shearDistance_nonneg (v:ℝ){A:ℝ}(hA:0 ≤ A)(z:Plane):0 ≤ shearDistance v A z:=by
  unfold shearDistance
  exact add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) hA)

@[simp] theorem shearDistance_neg (v A:ℝ)(z:Plane):
    shearDistance v A (-z)=shearDistance v A z:=by
  unfold shearDistance
  simp only [PiLp.neg_apply,abs_neg]
  rw [show -z 0+v*(-z 1)=-(z 0+v*z 1) by ring,abs_neg]

/-- The normalized ψ_{z0} coordinates in the paper (before translation).
The actual volume factor is planeFactor of this invertible map. -/
def localizationMap (v A L:ℝ)(hA:0 <A)(hL:0 <L):Plane≃L[ℝ]Plane:=
  upperShear v (A*L^2) (A^2*L^2) (by positivity) (by positivity)

@[simp] theorem localizationMap_zero (v A L:ℝ)(hA:0 <A)(hL:0 <L)(x:Plane):
    localizationMap v A L hA hL x 0=(x 0+v*x 1)/(A*L^2):=rfl

@[simp] theorem localizationMap_one (v A L:ℝ)(hA:0 <A)(hL:0 <L)(x:Plane):
    localizationMap v A L hA hL x 1=x 1/(A^2*L^2):=rfl

theorem localizationMap_distance (v A L:ℝ)(hA:0 <A)(hL:0 <L)(z:Plane):
    shearDistance v A z=A*L^2*
      (|localizationMap v A L hA hL z 0|+|localizationMap v A L hA hL z 1|):=by
  unfold shearDistance
  simp only [localizationMap_zero,localizationMap_one,abs_div,abs_of_nonneg
    (show 0 ≤ A*L^2 by positivity),abs_of_nonneg (show 0 ≤ A^2*L^2 by positivity)]
  field_simp

def localizationKernel (Ψ:Packet)(v A L:ℝ)(hA:0 <A)(hL:0 <L):Packet:=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (localizationMap v A L hA hL) Ψ

@[simp] theorem localizationKernel_apply (Ψ:Packet)(v A L:ℝ)(hA:0 <A)(hL:0 <L)(z:Plane):
    localizationKernel Ψ v A L hA hL z=Ψ (localizationMap v A L hA hL z):=rfl

end
end R532.Decoupling
