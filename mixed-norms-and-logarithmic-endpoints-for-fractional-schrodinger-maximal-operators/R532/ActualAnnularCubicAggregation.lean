module
public import R532.ActualAnnularCubicPieceIntegral
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

theorem cubic_mass_holder {ι:Type*}(P:Finset ι)(m v:ι→ℝ)(A M V:ℝ)
    (hA:2/3≤A)(hm:∀i∈P,0≤m i)(hv:∀i∈P,0≤v i)
    (hM:∑i∈P,m i≤M)(hV:∑i∈P,v i≤V):
    ∑i∈P,(m i)^A*(v i)^(1/3:ℝ)≤M^A*V^(1/3:ℝ):=by
  have hM0:0≤M:=(Finset.sum_nonneg hm).trans hM
  have hV0:0≤V:=(Finset.sum_nonneg hv).trans hV
  have H:=Real.inner_le_Lp_mul_Lq_of_nonneg P (f:=fun i=>(m i)^A) (g:=fun i=>(v i)^(1/3:ℝ))
    (p:=3/2) (q:=3) (by norm_num[Real.holderConjugate_iff])
    (fun i hi=>Real.rpow_nonneg (hm i hi) _) (fun i hi=>Real.rpow_nonneg (hv i hi) _)
  have he₁:(∑i∈P,((m i)^A)^(3/2:ℝ))=∑i∈P,(m i)^(A*(3/2)):=
    Finset.sum_congr rfl (fun i hi=>(Real.rpow_mul (hm i hi) _ _).symm)
  have he₂:(∑i∈P,((v i)^(1/3:ℝ))^(3:ℝ))=∑i∈P,v i:=by
    apply Finset.sum_congr rfl
    intro i hi
    rw[←Real.rpow_mul (hv i hi),show (1/3:ℝ)*3=1 by norm_num,Real.rpow_one]
  rw[he₁,he₂] at H
  refine H.trans ?_
  have Hm: ∑i∈P,(m i)^(A*(3/2))≤M^(A*(3/2)):=by
    exact (Real.sum_rpow_le_rpow_sum P hm (by linarith:1≤A*(3/2))).trans
      (Real.rpow_le_rpow (Finset.sum_nonneg hm) hM (by linarith))
  have Hm' :=Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi=>Real.rpow_nonneg (hm i hi) _)) Hm
      (show 0≤1/(3/2:ℝ) by norm_num)
  rw[←Real.rpow_mul hM0,show (A*(3/2))*(1/(3/2))=A by ring] at Hm'
  exact mul_le_mul Hm' (Real.rpow_le_rpow (Finset.sum_nonneg hv) hV (by norm_num))
    (Real.rpow_nonneg (Finset.sum_nonneg hv) _) (Real.rpow_nonneg hM0 _)

theorem cubic_piece_mass_sum (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (arg:ℝ→ℕ)(harg:Measurable arg)(X:ℕ→ℝ→ℝ)(hX:∀i,Measurable (X i))(L:ℝ)(hL:0<L)
    (P:Finset (ℕ×ℤ))(hP:E=⋃i∈P,cubicPartitionPiece E arg X L i):
    ∑i∈P,volume.real (cubicPartitionPiece E arg X L i)=volume.real E:=by
  have hd:PairwiseDisjoint (↑P) (cubicPartitionPiece E arg X L):=
    (cubicPartitionPiece_pairwise E arg X L hL).set_pairwise _
  have hMs:∀i∈P,MeasurableSet (cubicPartitionPiece E arg X L i):=
    fun i _=>cubicPartitionPiece_measurable E hE arg harg X hX L i
  have hFin:∀i∈P,volume (cubicPartitionPiece E arg X L i)≠⊤:=fun i _=>
    ne_top_of_le_ne_top hVol (measure_mono (cubicPartitionPiece_sub E arg X L i))
  conv_rhs=>rw[hP,measureReal_biUnion_finset hd hMs hFin]

end
end R532
