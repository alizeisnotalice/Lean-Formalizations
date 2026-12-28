module
public import R529.StepFactor

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

variable {n d:ℕ}

namespace StepDensity

lemma supportSet_measurable (P:StepDensity n):MeasurableSet P.supportSet:=
  measurableSet_lt measurable_const P.value_measurable

lemma rawFactor_nonneg (P:StepDensity n)(A:RadialMatrix n d)(x:Coord n)(v:Space n):0≤P.rawFactor A x v:=by
  apply Set.indicator_nonneg
  intro y hy
  exact div_nonneg (add_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) P.side_pos.le) (norm_nonneg _))
    (shiftAverage_nonneg _ _ _ _)) (by positivity)

lemma factor_measurable (P:StepDensity n)(A:RadialMatrix n d)(hA:IsUnit A):Measurable (P.factor A):=by
  apply ENNReal.measurable_ofReal.comp
  have hF:Measurable (fun p:Coord n×Space n=>((n:ℝ)^2/P.side*‖p.2‖+shiftAverage A P.side p.1 p.2)/((Real.pi+1)*d)):=
    ((measurable_const.mul measurable_snd.norm).add (shiftAverage_measurable A hA P.side_pos)).div_const _
  have H:=hF.indicator (measurable_fst P.supportSet_measurable)
  convert H using 1
  funext p
  by_cases h:p.1∈P.supportSet
  · rw [Set.indicator_of_mem (show p∈Prod.fst ⁻¹' P.supportSet from h)]
    exact indicator_of_mem h _
  · rw [Set.indicator_of_notMem (show p∉Prod.fst ⁻¹' P.supportSet from h)]
    exact indicator_of_notMem h _

lemma rawFactor_coord_dom (P:StepDensity n)(A:RadialMatrix n d)(hA:IsUnit A)(hn:0<n)
    (x:Coord n)(v:Space n)(hv:‖v‖=1):
    P.rawFactor A x v≤∑i:Fin n,P.rawFactor A x (coordinateUnit i):=by
  unfold rawFactor
  by_cases hx:x∈P.supportSet
  · simp_rw [indicator_of_mem hx,hv,coordinateUnit_norm,←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H:((n:ℝ)^2/P.side)≤(n:ℝ)*((n:ℝ)^2/P.side):=by
      have hn':(1:ℝ)≤n:=by exact_mod_cast hn
      exact le_mul_of_one_le_left (div_nonneg (sq_nonneg _) P.side_pos.le) hn'
    exact add_le_add H (shiftAverage_coord_dom A hA P.side_pos x v hv)
  · simp [indicator_of_notMem hx]

lemma factor_coord_dom (P:StepDensity n)(A:RadialMatrix n d)(hA:IsUnit A)(hn:0<n)
    (x:Coord n)(v:Space n)(hv:‖v‖=1):
    P.factor A (x,v)≤∑i:Fin n,P.factor A (x,coordinateUnit i):=by
  unfold factor
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>P.rawFactor_nonneg A x _)]
  exact ENNReal.ofReal_le_ofReal (P.rawFactor_coord_dom A hA hn x v hv)

lemma rawFactor_line (P:StepDensity n)(A:RadialMatrix n d)(hA:IsUnit A)
    (hd:0<d)(hsize:2*P.radius*((n:ℝ)^2/P.side)≤d)(x:Coord n)(v:Space n)(hv:‖v‖=1):
    ∫⁻ t:ℝ,P.factor A (x+t•WithLp.ofLp v,v)≤1:=by
  let S:Set ℝ:={t|0<P.value (x+t•WithLp.ofLp v)}
  let a:ℝ:=(n:ℝ)^2/P.side
  let b:ℝ:=(Real.pi+1)*d
  have ha:0≤a:=div_nonneg (sq_nonneg _) P.side_pos.le
  have hb:0<b:=by dsimp [b];positivity
  have hS:MeasurableSet S:=P.supportSet_measurable.preimage (by fun_prop)
  let f:ℝ→ℝ≥0∞:=fun t=>S.indicator (fun _=>ENNReal.ofReal a) t
  let g:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal (shiftAverage A P.side (x+t•WithLp.ofLp v) v)
  have hm:Measurable f:=measurable_const.indicator hS
  have hpath:Measurable (fun t:ℝ=>(x+t•WithLp.ofLp v,v)):=by fun_prop
  have hmg:Measurable g:=by
    change Measurable (ENNReal.ofReal ∘ (fun p:Coord n×Space n=>shiftAverage A P.side p.1 p.2) ∘ (fun t:ℝ=>(x+t•WithLp.ofLp v,v)))
    exact ENNReal.measurable_ofReal.comp ((shiftAverage_measurable A hA P.side_pos).comp hpath)
  have hpt(t:ℝ):P.factor A (x+t•WithLp.ofLp v,v)≤ENNReal.ofReal b⁻¹*(f t+g t):=by
    unfold factor rawFactor
    by_cases ht:t∈S
    · rw [Set.indicator_of_mem (show x+t•WithLp.ofLp v∈P.supportSet from ht),hv,mul_one]
      change ENNReal.ofReal ((a+shiftAverage A P.side (x+t•WithLp.ofLp v) v)/b)≤_
      rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hb.le),ENNReal.ofReal_add ha (shiftAverage_nonneg _ _ _ _)]
      dsimp [f,g]
      rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (show x+t•WithLp.ofLp v∉P.supportSet from ht),ENNReal.ofReal_zero]
      exact bot_le
  have hf:(∫⁻t,f t)≤ENNReal.ofReal (d:ℝ):=by
    unfold f
    rw [lintegral_indicator_const hS]
    calc
      _≤ENNReal.ofReal a*ENNReal.ofReal (2*P.radius):=by gcongr;exact support_line_mass P x v hv
      _≤_:=by rw [←ENNReal.ofReal_mul ha];apply ENNReal.ofReal_le_ofReal;dsimp [a];nlinarith [hsize]
  have hg:=shiftAverage_line A hA P.side_pos x v
  calc
    _≤∫⁻ t,ENNReal.ofReal b⁻¹*(f t+g t):=lintegral_mono hpt
    _=ENNReal.ofReal b⁻¹*((∫⁻t,f t)+(∫⁻t,g t)):=by rw [lintegral_const_mul (f:=fun t=>f t+g t) _ (hm.add hmg),lintegral_add_left hm]
    _≤ENNReal.ofReal b⁻¹*(ENNReal.ofReal (d:ℝ)+ENNReal.ofReal (Real.pi*d)):=by gcongr
    _=1:=by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
      have he:(d:ℝ)+Real.pi*d=b:=by dsimp [b];ring
      rw [he,inv_mul_cancel₀ hb.ne',ENNReal.ofReal_one]

def stepAbsoluteConstant : ℝ:=3*(2:ℝ)^22*(Real.pi+1)

lemma rawFactor_point (P:StepDensity n)(A:RadialMatrix n d)(hA:IsUnit A)(hn:0<n)(hd:0<d)
    (hM:radialTarget A P.tripleMeasure)(x:Coord n)(v:Fin n→Space n)(hv:∀i,‖v i‖=1):
    P.value x*|(columns (fun i=>WithLp.ofLp (v i))).det|≤(stepAbsoluteConstant*n)^n*∏i:Fin n,P.rawFactor A x (v i):=by
  by_cases hx:0<P.value x
  · let D:ℝ:=monoCount n d
    let b:ℝ:=(Real.pi+1)*d
    let δ:=|(columns (fun i=>WithLp.ofLp (v i))).det|
    have hD:0<D:=by dsimp [D];exact_mod_cast monoCount_pos n d
    have hb:0<b:=by dsimp [b];positivity
    have H:=actual_local_determinant hn A hA P.tripleMeasure hM (P.aroundCorner x) P.side_pos
      (show 0<P.value x/(3:ℝ)^n by positivity) (P.triple_density hx) v hv
    have he(i:Fin n):(n:ℝ)^2/P.side+(P.side^n)⁻¹*
        ∫y in cubeRect (P.aroundCorner x) P.side,directionalSpeed A (WithLp.toLp 2 y) (v i)=b*P.rawFactor A x (v i):=by
      rw [rawFactor,Set.indicator_of_mem hx,hv i,mul_one,shiftAverage_eq_cube A P.side_pos x (v i)]
      change (n:ℝ)^2/P.side+(P.side^n)⁻¹*(∫y in cubeRect (P.aroundCorner x) P.side,directionalSpeed A (WithLp.toLp 2 y) (v i))=
        b*(((n:ℝ)^2/P.side+(P.side^n)⁻¹*(∫y in cubeRect (P.aroundCorner x) P.side,directionalSpeed A (WithLp.toLp 2 y) (v i)))/b)
      field_simp [hb.ne']
    simp_rw [he,Finset.prod_mul_distrib,prod_const,Finset.card_univ,Fintype.card_fin] at H
    have hN:((d:ℝ)^n)≤(n:ℝ)^n*D:=by
      dsimp [D]
      exact_mod_cast (monoCount_degree_lower n d).trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow n))
    have hprod:0≤∏i:Fin n,P.rawFactor A x (v i):=prod_nonneg fun i _=>P.rawFactor_nonneg A x _
    have H':P.value x*δ*D≤((3:ℝ)^n)*((2:ℝ)^22)^n*(b^n*∏i:Fin n,P.rawFactor A x (v i)):=by
      have he: P.value x/(3:ℝ)^n*D*δ=P.value x*δ*D/(3:ℝ)^n:=by ring
      change P.value x/(3:ℝ)^n*D*δ≤_ at H
      rw [he] at H
      have h:= (div_le_iff₀ (by positivity:0<(3:ℝ)^n)).mp H
      nlinarith only [h]
    let K:ℝ:=stepAbsoluteConstant
    have hB:b^n=((Real.pi+1)^n)*(d:ℝ)^n:=by dsimp [b];rw [mul_pow]
    rw [hB] at H'
    have HH:P.value x*δ*D≤(K*n)^n*(∏i:Fin n,P.rawFactor A x (v i))*D:=by
      calc
        _≤ (3:ℝ)^n*((2:ℝ)^22)^n*((Real.pi+1)^n*(d:ℝ)^n*∏i:Fin n,P.rawFactor A x (v i)):=H'
        _≤ (3:ℝ)^n*((2:ℝ)^22)^n*((Real.pi+1)^n*((n:ℝ)^n*D)*∏i:Fin n,P.rawFactor A x (v i)):=by gcongr
        _=_:=by dsimp [K,stepAbsoluteConstant];simp only [mul_pow];ring
    exact (mul_le_mul_iff_left₀ hD).mp HH
  · have he:P.value x=0:=le_antisymm (le_of_not_gt hx) (P.value_nonneg x)
    rw [he,zero_mul]
    exact mul_nonneg (by unfold stepAbsoluteConstant;positivity) (prod_nonneg fun i _=>P.rawFactor_nonneg A x _)

end StepDensity
end
end R529
