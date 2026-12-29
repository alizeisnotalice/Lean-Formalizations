module
public import R532.ActualAnnularBroadHolder
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section

/-- True finite broad mass estimates, with exactly sum of the actual
mass and localized L² energy; no square-count factor. -/
theorem annular_broad_mass_sum {ι:Type*}(S:Finset ι)(a m e l q:ι→ℝ)
    (M H C:ℝ)(hM:0≤M)(hH:0≤H)(hC:0≤C)
    (hm:∀i∈S,0≤m i)(he:∀i∈S,0≤e i)
    (hmass:∑i∈S,m i≤M)(henergy:∑i∈S,e i^2≤H)
    (hl:∀i∈S,l i≤C*(m i)^(2/3:ℝ)*e i)
    (hq:∀i∈S,q i≤C^2*(m i)^(1/3:ℝ)*e i^2):
    (∑i∈S,l i)≤C*M^(2/3:ℝ)*Real.sqrt H ∧
    (∑i∈S,q i)≤C^2*M^(1/3:ℝ)*H:=by
  have hMi:∀i∈S,m i≤M:=fun i hi=>(Finset.single_le_sum hm hi).trans hmass
  have hmPow:∑i∈S,(m i)^(4/3:ℝ)≤M^(4/3:ℝ):=by
    calc
      _≤∑i∈S,m i*M^(1/3:ℝ):=by
        apply Finset.sum_le_sum
        intro i hi
        rw[show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add' (hm i hi) (by norm_num:(1:ℝ)+1/3≠0),Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm i hi) (hMi i hi) (by norm_num)) (hm i hi)
      _=(∑i∈S,m i)*M^(1/3:ℝ):=(Finset.sum_mul ..).symm
      _≤M*M^(1/3:ℝ):=mul_le_mul_of_nonneg_right hmass (Real.rpow_nonneg hM _)
      _=M^(4/3:ℝ):=by
        rw[show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add' hM (by norm_num:(1:ℝ)+1/3≠0),Real.rpow_one]
  have Hs:∑i∈S,((m i)^(2/3:ℝ))^2≤M^(4/3:ℝ):=by
    calc
      _=∑i∈S,(m i)^(4/3:ℝ):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw[←Real.rpow_two,←Real.rpow_mul (hm i hi)]
        -- rewrite via rpow_mul rather than expanding powers
        norm_num
      _≤_:=hmPow
  have hCross:∑i∈S,(m i)^(2/3:ℝ)*e i≤M^(2/3:ℝ)*Real.sqrt H:=by
    have hCS:=Real.sum_mul_le_sqrt_mul_sqrt S (fun i=>(m i)^(2/3:ℝ)) e
    refine hCS.trans ((mul_le_mul (Real.sqrt_le_sqrt Hs) (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw[Real.sqrt_eq_rpow,←Real.rpow_mul hM]
    norm_num
  constructor
  · calc
      _≤∑i∈S,C*(m i)^(2/3:ℝ)*e i:=Finset.sum_le_sum hl
      _=C*(∑i∈S,(m i)^(2/3:ℝ)*e i):=by rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
      _≤_:=by nlinarith[mul_le_mul_of_nonneg_left hCross hC]
  · calc
      _≤∑i∈S,C^2*(m i)^(1/3:ℝ)*e i^2:=Finset.sum_le_sum hq
      _≤∑i∈S,C^2*M^(1/3:ℝ)*e i^2:=Finset.sum_le_sum fun i hi=>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm i hi) (hMi i hi) (by norm_num)) (sq_nonneg C)) (sq_nonneg _)
      _=C^2*M^(1/3:ℝ)*(∑i∈S,e i^2):=by rw[Finset.mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left henergy (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hM _))
end
end R532
