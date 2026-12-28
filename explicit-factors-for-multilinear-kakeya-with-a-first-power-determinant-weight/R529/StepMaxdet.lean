module
public import R529.RowNormGeometry
public import R529.MaxdetNorm

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
variable {n d:ℕ}

lemma columnMatrix_det_column_smul (v:Fin n→Space n)(c:Fin n→ℝ):
    (columnMatrix (fun i=>c i•v i)).det=(∏i,c i)*(columnMatrix v).det:=by
  have H:columnMatrix (fun i=>c i•v i)=columnMatrix v*Matrix.diagonal c:=by
    ext i j
    rw [Matrix.mul_diagonal,columnMatrix_apply,columnMatrix_apply]
    change c j*v j i=v j i*c j
    ring
  rw [H,Matrix.det_mul,Matrix.det_diagonal,mul_comm]

lemma StepDensity.rawFactor_smul (P:StepDensity n){d:ℕ}(A:RadialMatrix n d)(x:Coord n)(c:ℝ)(v:Space n):
    P.rawFactor A x (c•v)=|c| * P.rawFactor A x v:=by
  unfold StepDensity.rawFactor
  by_cases hx:x∈P.supportSet
  · simp_rw [indicator_of_mem hx,norm_smul,Real.norm_eq_abs,shiftAverage_smul]
    ring
  · simp [indicator_of_notMem hx]

lemma StepDensity.rawFactor_homogeneous_point (P:StepDensity n){d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(hn:0<n)(hd:0<d)
    (hM:radialTarget A P.tripleMeasure)(x:Coord n)(v:Fin n→Space n)(hv:∀i,v i≠0):
    P.value x*|(columnMatrix v).det|≤(StepDensity.stepAbsoluteConstant*n)^n*∏i,P.rawFactor A x (v i):=by
  let u:Fin n→Space n:=fun i=>‖v i‖⁻¹•v i
  have hp(i:Fin n):0<‖v i‖:=norm_pos_iff.mpr (hv i)
  have hu(i:Fin n):‖u i‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (hp i).ne']
  have he(i:Fin n):‖v i‖•u i=v i:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (hp i).ne',one_smul]
  have H:=P.rawFactor_point A hA hn hd hM x u hu
  change P.value x*|(columnMatrix u).det|≤_ at H
  have hdet:|(columnMatrix v).det|=(∏i:Fin n,‖v i‖)*|(columnMatrix u).det|:=by
    nth_rw 1 [←show (fun i=>‖v i‖•u i)=v from funext he]
    rw [columnMatrix_det_column_smul,abs_mul,abs_of_nonneg (prod_nonneg fun i _=>norm_nonneg _)]
  have hraw(i:Fin n):P.rawFactor A x (v i)=‖v i‖*P.rawFactor A x (u i):=by
    nth_rw 1 [←he i]
    rw [P.rawFactor_smul,abs_of_nonneg (norm_nonneg _)]
  rw [hdet]
  simp_rw [hraw,Finset.prod_mul_distrib]
  calc
    _=(∏i:Fin n,‖v i‖)*(P.value x*|(columnMatrix u).det|):=by ring
    _≤(∏i:Fin n,‖v i‖)*((StepDensity.stepAbsoluteConstant*n)^n*∏i,P.rawFactor A x (u i)):=mul_le_mul_of_nonneg_left H (prod_nonneg fun i _=>norm_nonneg _)
    _=_:=by ring

def rowComparisonConstant:ℝ:=min 1 gaussianAbsConstant
lemma rowComparisonConstant_pos:0<rowComparisonConstant:=lt_min zero_lt_one gaussianAbsConstant_pos

lemma rowNorm_ge_directional (A:RadialMatrix n d)(s:ℝ){a:ℝ}(ha:0≤a)(x:Coord n)(v:Space n):
    rowComparisonConstant*(a*‖v‖+shiftAverage A s x v)≤rowNorm A s a x v:=by
  have hc1:rowComparisonConstant≤1:=min_le_left _ _
  have hc2:rowComparisonConstant≤gaussianAbsConstant:=min_le_right _ _
  unfold rowNorm
  have h1:=mul_le_mul_of_nonneg_right hc1 (mul_nonneg ha (norm_nonneg v))
  have h2:=mul_le_mul_of_nonneg_right hc2 (shiftAverage_nonneg A s x v)
  have h3:=mul_le_mul_of_nonneg_left (norm_le_coordinate_sum v) ha
  nlinarith only [h1,h2,h3]

lemma column_ne_of_isUnit (v:Fin n→Space n)(hV:IsUnit (columnMatrix v))(i:Fin n):v i≠0:=by
  intro h
  have hd: (columnMatrix v).det=0:=by
    rw [←Matrix.det_transpose]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    rw [Matrix.transpose_apply,columnMatrix_apply,h]
    rfl
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hV)) hd

def higherDetConstant (n:ℕ):ℝ:=(StepDensity.stepAbsoluteConstant*n/((Real.pi+1)*rowComparisonConstant))^n

theorem StepDensity.actual_maxdet (P:StepDensity n)(hn:0<n)(A:RadialMatrix n P.degree)(hA:IsUnit A)
    (hM:radialTarget A P.tripleMeasure)(x:Coord n)(hx:0<P.value x):
    ∃v:Fin n→Space n,IsUnit (columnMatrix v)∧
      P.value x*|(columnMatrix v).det| *(P.degree:ℝ)^n≤higherDetConstant n ∧
      (∀w:Space n,‖w‖≤(n:ℝ)*rowNorm A P.side ((n:ℝ)^2/P.side) x (R450.matCLM (columnMatrix v) w)):=by
  let a:ℝ:=(n:ℝ)^2/P.side
  let N:=rowNorm A P.side a x
  have ha:0<a:=div_pos (by positivity) P.side_pos
  have hNpos(w:Space n)(hw:w≠0):0<N w:=(mul_pos ha (norm_pos_iff.mpr hw)).trans_le (rowNorm_coercive A P.side ha.le x w)
  obtain ⟨v,hv,hV,hmax⟩:=actual_maxdet_gauge N (rowNorm_continuous A hA P.side_pos ha.le x)
    (rowNorm_nonneg A ha.le x) (rowNorm_smul A P.side a x) hNpos
    (rowNorm_unitBall_compact A hA P.side_pos ha x)
  refine ⟨v,hV,?_,?_⟩
  · let b:ℝ:=(Real.pi+1)*P.degree
    let c:=rowComparisonConstant
    have hcp:0<c:=rowComparisonConstant_pos
    have hbp:0<b:=by dsimp [b];positivity [P.degree_pos]
    have H:=P.rawFactor_homogeneous_point A hA hn P.degree_pos hM x v (column_ne_of_isUnit v hV)
    have hraw(i:Fin n):P.rawFactor A x (v i)≤(c*b)⁻¹:=by
      have H1:=rowNorm_ge_directional A P.side ha.le x (v i)
      have H2:=H1.trans (hv i)
      have he:P.rawFactor A x (v i)=(a*‖v i‖+shiftAverage A P.side x (v i))/b:=by
        unfold StepDensity.rawFactor
        rw [indicator_of_mem hx]
      rw [he,←one_div,div_le_div_iff₀ hbp (mul_pos hcp hbp)]
      have hh:=mul_le_mul_of_nonneg_right H2 hbp.le
      simpa only [one_mul,←mul_assoc,mul_comm (a*‖v i‖+shiftAverage A P.side x (v i)) c] using hh
    have hprod:∏i:Fin n,P.rawFactor A x (v i)≤((c*b)⁻¹)^n:=by
      calc
        _≤∏i:Fin n,(c*b)⁻¹:=Finset.prod_le_prod₀ (fun i _=>P.rawFactor_nonneg A x _) (fun i _=>hraw i)
        _=_:=by simp
    have hh:=H.trans (mul_le_mul_of_nonneg_left hprod (by unfold StepDensity.stepAbsoluteConstant;positivity))
    have hdegree:0<(P.degree:ℝ):=by exact_mod_cast P.degree_pos
    calc
      _≤((StepDensity.stepAbsoluteConstant*n)^n*((c*b)⁻¹)^n)*(P.degree:ℝ)^n:=mul_le_mul_of_nonneg_right hh (by positivity)
      _=_:=by
        unfold higherDetConstant
        rw [←mul_pow,←mul_pow]
        congr 1
        dsimp [b,c]
        field_simp [hdegree.ne',rowComparisonConstant_pos.ne',show Real.pi+1≠0 by positivity]
  · intro w
    calc
      _≤∑i:Fin n,|w i|:=norm_le_coordinate_sum w
      _≤∑i:Fin n,N (R450.matCLM (columnMatrix v) w):=Finset.sum_le_sum fun i _=>hmax w i
      _=_:=by simp [N,a,mul_comm]

end
end R529
