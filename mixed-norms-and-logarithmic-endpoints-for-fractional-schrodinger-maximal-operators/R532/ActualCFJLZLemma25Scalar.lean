module
public import R532.ActualCFJLZLemma25Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

theorem heavy_incidence_factor {c δ T a u β d η:ℝ}
    (hδ:0<δ)(hT:0<T)(ha:0<a)(hu:0<u):
    c*δ^(2*η-d/2)*((T/a)*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ)*a =
      c*δ^(2*η-(d+β)/2)*T^(-1/2:ℝ)*(u*a)^(3/2:ℝ) :=by
  rw [Real.mul_rpow (div_nonneg hT.le ha.le) (Real.rpow_nonneg hδ.le _),
    Real.div_rpow hT.le ha.le,←Real.rpow_mul hδ.le,Real.mul_rpow hu.le ha.le]
  have hδeq:δ^(2*η-d/2)*δ^(β*(-1/2))=δ^(2*η-(d+β)/2):=by
    rw [←Real.rpow_add hδ]
    congr 1
    ring
  have haeq:a^(3/2:ℝ)*a^(-1/2:ℝ)=a:=by
    rw [←Real.rpow_add ha,show (3/2:ℝ)+(-1/2)=1 by norm_num,Real.rpow_one]
  calc
    _=c*(δ^(2*η-d/2)*δ^(β*(-1/2)))*T^(-1/2:ℝ)*u^(3/2:ℝ)*(a/a^(-1/2:ℝ)):=by ring
    _=_:=by
      have he:a/a^(-1/2:ℝ)=a^(3/2:ℝ):=(div_eq_iff (Real.rpow_pos_of_pos ha (-1/2:ℝ)).ne').mpr haeq.symm
      rw [hδeq,he]
      ring

/-- Scalar elimination of the selected mass size and count.  This is
the exact finite analogue of the final two inequalities of Lemma2.5,
retaining every constant and the two dyadic pigeonhole losses. -/
theorem heavy_bad_mass_bound {c δ T a u β d η err X J N C Y Q:ℝ}
    (hc:0<c)(hδ:0<δ)(hT:0<T)(ha:0<a)(hu:0<u)(hX:0<X)(hJ:0<J)(hN:0<N)
    (hC:0<C)(hY:0 ≤ Y)(hQ:0 ≤ Q)(herr:err ≤ a/2)
    (hUa:X ≤ 8*J*u*a)
    (hI:c*δ^(2*η-d/2)*((T/a)*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ)*(Y/(J*N))/C ≤ Q/(a-err)):
    Y  ≤  (2*Q*(J*N)*C)/
      (c*δ^(2*η-(d+β)/2)*T^(-1/2:ℝ)*(X/(8*J))^(3/2:ℝ)) :=by
  have hAerr:0<a-err:=by linarith
  have hRatio:a/(a-err) ≤ 2:=(div_le_iff₀ hAerr).mpr (by linarith)
  have hMul:=mul_le_mul_of_nonneg_right hI ha.le
  have hEq:c*δ^(2*η-d/2)*((T/a)*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ)*(Y/(J*N))/C*a =
      (c*δ^(2*η-d/2)*((T/a)*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ)*a)*Y/(J*N*C):=by ring
  rw [hEq,heavy_incidence_factor hδ hT ha hu] at hMul
  have hRight:Q/(a-err)*a ≤ 2*Q:=by
    calc
      _=Q*(a/(a-err)):=by ring
      _ ≤ Q*2:=mul_le_mul_of_nonneg_left hRatio hQ
      _=_:=by ring
  have hU: X/(8*J) ≤ u*a:=(div_le_iff₀ (by positivity)).mpr (by linarith only [hUa,show u*a*(8*J)=8*J*u*a by ring])
  have hL: c*δ^(2*η-(d+β)/2)*T^(-1/2:ℝ)*(X/(8*J))^(3/2:ℝ)*Y/(J*N*C) ≤ 2*Q :=by
    have h:=Real.rpow_le_rpow (show 0 ≤ X/(8*J) by positivity) hU (by norm_num : (0:ℝ) ≤ 3/2)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by positivity)) hY) (by positivity)).trans (hMul.trans hRight)
  have hDen:0<c*δ^(2*η-(d+β)/2)*T^(-1/2:ℝ)*(X/(8*J))^(3/2:ℝ):=by positivity
  rw [div_le_iff₀ (by positivity :0<J*N*C)] at hL
  apply (le_div_iff₀ hDen).mpr
  convert hL using 1 <;> ring

end R532.CFJLZSelection
