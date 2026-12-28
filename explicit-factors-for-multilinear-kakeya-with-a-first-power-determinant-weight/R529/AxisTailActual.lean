module
public import R529.AxisVariation

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

lemma unitCube_coord_integrable {n:ℕ}{f:(Fin (n+1)→ℝ)→ℝ}(hf:IntegrableOn f (unitCube (n+1)) volume)
    (i:Fin (n+1)):
    IntegrableOn (fun z:Fin n→ℝ=>∫t in Set.Ioc 0 1,f (coordInsert i t z)) (unitCube n) volume:=by
  let e:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i).symm
  have h:=rectangle_coordinate_chart (fun _:Fin (n+1)=>Set.Ioc (0:ℝ) 1) (fun _=>measurableSet_Ioc) i
  have hI:=h.integrable_comp_emb e.measurableEmbedding |>.mpr hf
  exact hI.integral_prod_right

theorem axisApprox_global_error {n:ℕ}{f:(Fin n→ℝ)→E}(hf:ContDiff ℝ 1 f)
    (hUnit:∀x∈closedUnitCube n,‖f x‖=1)(i:Fin n)(k:ℕ):
    (∫x in unitCube n,‖f x-axisApprox f i k x‖^2)≤
      2*dyadicLength k*(∫x in unitCube n,axisSpeed f i x):=by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    let G: (Fin (n+1)→ℝ)→ℝ:=fun x=>‖f x-axisApprox f i k x‖^2
    let L: (Fin (n+1)→ℝ)→ℝ:=axisSpeed f i
    have hG:=axisApprox_error_sq_integrable hf.continuous hUnit i k
    have hL:=continuous_unitCube_integrable (axisSpeed_continuous hf i)
    change (∫x in rectangle (fun _:Fin (n+1)=>Set.Ioc (0:ℝ) 1),G x)≤
      2*dyadicLength k*(∫x in rectangle (fun _:Fin (n+1)=>Set.Ioc (0:ℝ) 1),L x)
    rw [rectangle_coordinate_integral _ (fun _=>measurableSet_Ioc) i hG,
      rectangle_coordinate_integral _ (fun _=>measurableSet_Ioc) i hL,← integral_const_mul]
    apply integral_mono_ae (unitCube_coord_integrable hG i) ((unitCube_coord_integrable hL i).const_mul _)
    filter_upwards [ae_restrict_mem (unitCube_measurable n)] with z hz
    exact axisApprox_slice_error hf hUnit i z (unitCube_subset_closed _ hz)

lemma grid_mean_error {n N:ℕ}{f g:(Fin n→ℝ)→E}
    (hf:IntegrableOn f (unitCube n) volume)(hg:IntegrableOn g (unitCube n) volume)
    (hs:IntegrableOn (fun x=>‖f x-g x‖^2) (unitCube n) volume):
    (Fintype.card (TensorBits n N):ℝ)⁻¹*∑a:TensorBits n N,‖boxMean f a-boxMean g a‖^2≤
      ∫x in unitCube n,‖f x-g x‖^2:=by
  rw [tensor_card_measure,mul_sum,integral_bitBoxes hs]
  apply sum_le_sum
  intro a ha
  let μ:Measure (Fin n→ℝ):=volume.restrict (bitBox a)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ,bitBox_volume];exact ENNReal.ofReal_lt_top⟩
  have hf':Integrable f μ:=hf.mono_set (bitBox_subset a)
  have hg':Integrable g μ:=hg.mono_set (bitBox_subset a)
  have he:boxMean f a-boxMean g a=normalizedMean μ (fun x=>f x-g x):=by
    rw [boxMean,boxMean,normalizedMean,normalizedMean,normalizedMean,integral_sub hf' hg',smul_sub]
  rw [he,← cellMass a]
  exact normalizedMean_sq_le μ (by dsimp [μ];rw [cellMass];exact pow_pos (dyadicLength_pos N) n)
    (hf'.sub hg') (hs.mono_set (bitBox_subset a))

theorem actual_tensor_marginal_tail {n N:ℕ}{f:(Fin n→ℝ)→E}(hf:ContDiff ℝ 1 f)
    (hUnit:∀x∈closedUnitCube n,‖f x‖=1)(i:Fin n)(k:ℕ):
    (∑a:TensorBits n N,if k < bitLevel (a i) then ‖tensorCoeff (boxMean f) a‖^2 else 0)≤
      2*dyadicLength k*(∫x in unitCube n,axisSpeed f i x):=by
  by_cases hk:k≤N
  · have h:=tensor_tail (boxMean f) (boxMean (axisApprox f i k)) i k
      (fun j hj a=>axisApprox_mean_flip hk hf.continuous i j hj a)
    exact (h.trans (grid_mean_error (continuous_unitCube_integrable hf.continuous) (axisApprox_integrable hf.continuous hUnit i k)
      (axisApprox_error_sq_integrable hf.continuous hUnit i k))).trans (axisApprox_global_error hf hUnit i k)
  · have h:∀a:TensorBits n N,¬k < bitLevel (a i):=fun a hn=>hk (hn.le.trans (bitLevel_max _))
    simp_rw [if_neg (h _),sum_const_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (dyadicLength_pos k).le) (integral_nonneg (fun _=>norm_nonneg _))

end
end R529
