module
public import R529.AxisApprox
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def axisSpeed {n:ℕ}(f:(Fin n→ℝ)→E)(i:Fin n)(x:Fin n→ℝ):ℝ :=
  ‖fderiv ℝ f x (Pi.single i 1)‖

lemma axisSpeed_continuous {n:ℕ}{f:(Fin n→ℝ)→E}(hf:ContDiff ℝ 1 f)(i:Fin n):
    Continuous (axisSpeed f i):=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm

lemma coordInsert_derivative {n:ℕ}(i:Fin (n+1))(z:Fin n→ℝ)(t:ℝ):
    HasDerivAt (fun s=>coordInsert i s z) (Pi.single i 1) t:=by
  rw [hasDerivAt_pi]
  intro j
  rcases i.eq_self_or_eq_succAbove j with h|⟨l,h⟩
  · subst j;simpa only [coordInsert_same,Pi.single_eq_same] using hasDerivAt_id' t
  · subst j;simpa only [coordInsert_other,Pi.single_eq_of_ne (Fin.succAbove_ne _ _)] using hasDerivAt_const t (z l)

lemma coordFunction_derivative {n:ℕ}{f:(Fin (n+1)→ℝ)→E}(hf:ContDiff ℝ 1 f)(i:Fin (n+1))
    (z:Fin n→ℝ)(t:ℝ):
    HasDerivAt (fun s=>f (coordInsert i s z)) (fderiv ℝ f (coordInsert i t z) (Pi.single i 1)) t:=
  ((hf.differentiable one_ne_zero) (coordInsert i t z)).hasFDerivAt.comp_hasDerivAt t (coordInsert_derivative i z t)

lemma coordInsert_unit {n:ℕ}(i:Fin (n+1))(z:Fin n→ℝ)(hz:z∈closedUnitCube n)
    {t:ℝ}(ht:t∈Set.Icc 0 1):coordInsert i t z∈closedUnitCube (n+1):=by
  constructor <;> intro j <;> rcases i.eq_self_or_eq_succAbove j with h|⟨l,h⟩
  · subst j;simpa [coordInsert_same] using ht.1
  · subst j;simpa [coordInsert_other] using hz.1 l
  · subst j;simpa [coordInsert_same] using ht.2
  · subst j;simpa [coordInsert_other] using hz.2 l

lemma axisLocal_point_error {n k:ℕ}{f:(Fin (n+1)→ℝ)→E}(hf:ContDiff ℝ 1 f)
    (hUnit:∀x∈closedUnitCube (n+1),‖f x‖=1)(i:Fin (n+1))(z:Fin n→ℝ)(hz:z∈closedUnitCube n)
    (c:AxisBits k){t:ℝ}(ht:t∈dyadicCell c):
    ‖f (coordInsert i t z)-axisLocal f i c (coordInsert i t z)‖^2≤
      2*(∫s in dyadicCell c,axisSpeed f i (coordInsert i s z)):=by
  let F:ℝ→E:=fun s=>f (coordInsert i s z)
  let D:ℝ→E:=fun s=>fderiv ℝ f (coordInsert i s z) (Pi.single i 1)
  have hD:Continuous D:=by
    apply ((hf.continuous_fderiv one_ne_zero).comp _).clm_apply continuous_const
    exact (coordInsert_continuous i).comp (continuous_id.prodMk continuous_const)
  have hft:(∫s in dyadicLeft c..t,D s)=F t-F (dyadicLeft c):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>coordFunction_derivative hf i z s) (hD.intervalIntegrable _ _)
  have H:‖F t-F (dyadicLeft c)‖≤∫ s in dyadicCell c,axisSpeed f i (coordInsert i s z):=by
    rw [←hft]
    apply (intervalIntegral.norm_integral_le_integral_norm ht.1.le).trans
    rw [intervalIntegral.integral_of_le ht.1.le]
    apply setIntegral_mono_set ((hD.norm.intervalIntegrable (dyadicLeft c) (dyadicLeft c+dyadicLength k)).1)
      (Eventually.of_forall (fun _=>norm_nonneg _)) 
    exact Eventually.of_forall (fun x hx=>Set.Ioc_subset_Ioc_right ht.2 hx)
  have h₂:‖F t-F (dyadicLeft c)‖≤2:=by
    calc
      _≤‖F t‖+‖F (dyadicLeft c)‖:=norm_sub_le _ _
      _=2:=by
        rw [hUnit _ (coordInsert_unit i z hz ⟨(dyadicCell_subset c ht).1.le,(dyadicCell_subset c ht).2⟩),
          hUnit _ (coordInsert_unit i z hz ⟨(dyadicLeft_bounds c).1,by linarith [(dyadicLeft_bounds c).2,dyadicLength_pos k]⟩)]
        norm_num
  rw [axisLocal_coordInsert]
  change ‖F t-F (dyadicLeft c)‖^2≤_
  nlinarith [norm_nonneg (F t-F (dyadicLeft c))]

lemma axisApprox_slice_error {n k:ℕ}{f:(Fin (n+1)→ℝ)→E}(hf:ContDiff ℝ 1 f)
    (hUnit:∀x∈closedUnitCube (n+1),‖f x‖=1)(i:Fin (n+1))(z:Fin n→ℝ)(hz:z∈closedUnitCube n):
    (∫t in Set.Ioc (0:ℝ) 1,‖f (coordInsert i t z)-axisApprox f i k (coordInsert i t z)‖^2)≤
      2*dyadicLength k*(∫t in Set.Ioc (0:ℝ) 1,axisSpeed f i (coordInsert i t z)):=by
  let F:ℝ→E:=fun t=>f (coordInsert i t z)
  let G:ℝ→ℝ:=fun t=>‖f (coordInsert i t z)-axisApprox f i k (coordInsert i t z)‖^2
  let L:ℝ→ℝ:=fun t=>axisSpeed f i (coordInsert i t z)
  have hIns:Continuous (fun t=>coordInsert i t z):=(coordInsert_continuous i).comp (continuous_id.prodMk continuous_const)
  have hLc:Continuous L:=(axisSpeed_continuous hf i).comp hIns
  have hL:IntegrableOn L (Set.Ioc (0:ℝ) 1) volume:=
    hLc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hG:IntegrableOn G (Set.Ioc (0:ℝ) 1) volume:=by
    letI:IsFiniteMeasure ((volume:Measure ℝ).restrict (Set.Ioc 0 1)):=⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];simp⟩
    apply Integrable.mono' (integrable_const (4:ℝ))
      ((((hf.continuous.comp hIns).stronglyMeasurable.sub
        ((axisApprox_stronglyMeasurable hf.continuous i k).comp_measurable hIns.measurable)).norm.pow 2).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hi:=coordInsert_unit i z hz ⟨ht.1.le,ht.2⟩
    have ht' : t∈⋃c:AxisBits k,dyadicCell c:=dyadicCells_cover.symm ▸ ht
    obtain ⟨c,hc⟩:=mem_iUnion.mp ht'
    have hA:‖axisApprox f i k (coordInsert i t z)‖=1:=by
      rw [axisApprox_eq_local f i c (by rwa [coordInsert_same]),axisLocal_unit hUnit _ _ hi]
    have H:=norm_sub_le (f (coordInsert i t z)) (axisApprox f i k (coordInsert i t z))
    rw [hUnit _ hi,hA] at H
    change ‖‖f (coordInsert i t z)-axisApprox f i k (coordInsert i t z)‖^2‖≤4
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (f (coordInsert i t z)-axisApprox f i k (coordInsert i t z))]
  change (∫t in Set.Ioc (0:ℝ) 1,G t)≤2*dyadicLength k*(∫t in Set.Ioc (0:ℝ) 1,L t)
  rw [←dyadicCells_cover (N:=k),integral_iUnion_fintype (s:=fun c:AxisBits k=>dyadicCell c) (fun _=>measurableSet_Ioc) dyadicCells_disjoint
    (fun a=>hG.mono_set (dyadicCell_subset a)),integral_iUnion_fintype (s:=fun c:AxisBits k=>dyadicCell c) (fun _=>measurableSet_Ioc) dyadicCells_disjoint
    (fun a=>hL.mono_set (dyadicCell_subset a)),Finset.mul_sum]
  apply sum_le_sum
  intro c hc
  calc
    _≤∫t in dyadicCell c,(2*(∫s in dyadicCell c,L s)):=by
      apply setIntegral_mono_on (hG.mono_set (dyadicCell_subset c)) (integrableOn_const (by rw [dyadicCell_measure];exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
      intro t ht
      change ‖f (coordInsert i t z)-axisApprox f i k (coordInsert i t z)‖^2≤_
      rw [axisApprox_eq_local f i c (by rwa [coordInsert_same])]
      exact axisLocal_point_error hf hUnit i z hz c ht
    _=_:=by rw [integral_const,measureReal_def,Measure.restrict_apply_univ,dyadicCell_measure,ENNReal.toReal_ofReal (dyadicLength_pos k).le,smul_eq_mul];ring

end
end R529
