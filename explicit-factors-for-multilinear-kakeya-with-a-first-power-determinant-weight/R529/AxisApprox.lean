module
public import R529.CoordinateFubini

@[expose] public section
namespace R529
open Set MeasureTheory Finset Filter
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def axisLocal {n k:ℕ}(f:(Fin n→ℝ)→E)(i:Fin n)(c:AxisBits k)(x:Fin n→ℝ):E:=
  f (Function.update x i (dyadicLeft c))

lemma axisLocal_continuous {n k:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f)(i:Fin n)(c:AxisBits k):
    Continuous (axisLocal f i c):=by
  apply hf.comp
  apply continuous_pi
  intro j
  by_cases h:j=i
  · subst j;simpa [Function.update_self] using (continuous_const:Continuous (fun _:Fin n→ℝ=>dyadicLeft c))
  · simpa [Function.update_of_ne h] using (continuous_apply j:Continuous (fun x:Fin n→ℝ=>x j))

def axisSlab {n k:ℕ}(i:Fin n)(c:AxisBits k):Set (Fin n→ℝ):={x | x i∈dyadicCell c}

lemma axisSlab_measurable {n k:ℕ}(i:Fin n)(c:AxisBits k):MeasurableSet (axisSlab i c):=
  measurableSet_Ioc.preimage (measurable_pi_apply i)

def axisApprox {n:ℕ}(f:(Fin n→ℝ)→E)(i:Fin n)(k:ℕ)(x:Fin n→ℝ):E:=
  ∑c:AxisBits k,(axisSlab i c).indicator (axisLocal f i c) x

lemma axisApprox_eq_local {n k:ℕ}(f:(Fin n→ℝ)→E)(i:Fin n)(c:AxisBits k){x:Fin n→ℝ}
    (hx:x i∈dyadicCell c):axisApprox f i k x=axisLocal f i c x:=by
  classical
  unfold axisApprox
  rw [Finset.sum_eq_single c (fun b _ hbc=>?_) (fun h=>False.elim (h (Finset.mem_univ _))),indicator_of_mem (show x∈axisSlab i c from hx)]
  have H:x i∉dyadicCell b:=fun hb=>Set.disjoint_left.mp (dyadicCells_disjoint hbc) hb hx
  exact indicator_of_notMem (show x∉axisSlab i b from H) _

lemma axisApprox_stronglyMeasurable {n:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f)(i:Fin n)(k:ℕ):
    StronglyMeasurable (axisApprox f i k):=by
  unfold axisApprox
  convert Finset.stronglyMeasurable_sum (Finset.univ:Finset (AxisBits k))
    (fun c _=>(axisLocal_continuous hf i c).stronglyMeasurable.indicator (axisSlab_measurable i c)) using 1
  funext x
  rw [Finset.sum_apply]

lemma axisLocal_unit {n k:ℕ}{f:(Fin n→ℝ)→E}(hUnit:∀x∈closedUnitCube n,‖f x‖=1)
    (i:Fin n)(c:AxisBits k){x:Fin n→ℝ}(hx:x∈closedUnitCube n):‖axisLocal f i c x‖=1:=by
  apply hUnit
  constructor <;> intro j <;> by_cases h:j=i
  · subst j;rw [Function.update_self];exact (dyadicLeft_bounds c).1
  · rw [Function.update_of_ne h];exact hx.1 j
  · subst j;rw [Function.update_self];linarith [(dyadicLeft_bounds c).2,dyadicLength_pos k]
  · rw [Function.update_of_ne h];exact hx.2 j

lemma axisApprox_unit {n:ℕ}{f:(Fin n→ℝ)→E}(hUnit:∀x∈closedUnitCube n,‖f x‖=1)
    (i:Fin n)(k:ℕ){x:Fin n→ℝ}(hx:x∈unitCube n):‖axisApprox f i k x‖=1:=by
  have H:x i∈⋃c:AxisBits k,dyadicCell c:=dyadicCells_cover.symm ▸ hx i (Set.mem_univ _)
  obtain ⟨c,hc⟩:=mem_iUnion.mp H
  rw [axisApprox_eq_local f i c hc,axisLocal_unit hUnit i c (unitCube_subset_closed n hx)]

lemma unitCube_finite (n:ℕ):IsFiniteMeasure ((volume:Measure (Fin n→ℝ)).restrict (unitCube n)):=
  ⟨by rw [Measure.restrict_apply_univ,unitCube_volume];exact ENNReal.one_lt_top⟩

lemma axisApprox_integrable {n:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f)
    (hUnit:∀x∈closedUnitCube n,‖f x‖=1)(i:Fin n)(k:ℕ):
    IntegrableOn (axisApprox f i k) (unitCube n) volume:=by
  letI:=unitCube_finite n
  apply Integrable.mono' (integrable_const (1:ℝ)) (axisApprox_stronglyMeasurable hf i k).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (unitCube_measurable n)] with x hx
  rw [axisApprox_unit hUnit i k hx]

lemma axisApprox_error_sq_integrable {n:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f)
    (hUnit:∀x∈closedUnitCube n,‖f x‖=1)(i:Fin n)(k:ℕ):
    IntegrableOn (fun x=>‖f x-axisApprox f i k x‖^2) (unitCube n) volume:=by
  letI:=unitCube_finite n
  apply Integrable.mono' (integrable_const (4:ℝ))
    (((hf.stronglyMeasurable.sub (axisApprox_stronglyMeasurable hf i k)).norm.pow 2).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (unitCube_measurable n)] with x hx
  have H:‖f x-axisApprox f i k x‖≤2:=by
    have h:=norm_sub_le (f x) (axisApprox f i k x)
    rw [hUnit _ (unitCube_subset_closed n hx),axisApprox_unit hUnit i k hx] at h;linarith
  change ‖‖f x-axisApprox f i k x‖^2‖≤4
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (f x-axisApprox f i k x)]

lemma axisLocal_on_fine {n N k:ℕ}(hk:k≤N)(f:(Fin n→ℝ)→E)(i:Fin n)(a:TensorBits n N):
    Set.EqOn (axisApprox f i k) (axisLocal f i (takeBits hk (a i))) (bitBox a):=
  fun x hx=>axisApprox_eq_local _ _ _ (dyadicCell_nested hk _ (hx i (Set.mem_univ _)))

lemma axisLocal_coordInsert {n k:ℕ}(f:(Fin (n+1)→ℝ)→E)(i:Fin (n+1))(c:AxisBits k)(t:ℝ)(z:Fin n→ℝ):
    axisLocal f i c (coordInsert i t z)=f (coordInsert i (dyadicLeft c) z):=by
  unfold axisLocal
  congr 1
  funext j
  rcases i.eq_self_or_eq_succAbove j with h|⟨l,h⟩
  · subst j;rw [Function.update_self,coordInsert_same]
  · subst j;rw [Function.update_of_ne (Fin.succAbove_ne _ _),coordInsert_other,coordInsert_other]

lemma axisApprox_mean_local {n N k:ℕ}(hk:k≤N){f:(Fin n→ℝ)→E}(i:Fin n)(a:TensorBits n N):
    boxMean (axisApprox f i k) a=boxMean (axisLocal f i (takeBits hk (a i))) a:=by
  unfold boxMean normalizedMean
  congr 1
  exact setIntegral_congr_fun (bitBox_measurable a) (axisLocal_on_fine hk f i a)

lemma axisApprox_mean_flip {n N k:ℕ}(hk:k≤N){f:(Fin n→ℝ)→E}(hf:Continuous f)(i:Fin n)
    (j:Fin N)(hj:k ≤ j.val)(a:TensorBits n N):
    boxMean (axisApprox f i k) (tensorFlip i j a)=boxMean (axisApprox f i k) a:=by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    rw [axisApprox_mean_local hk,axisApprox_mean_local hk,tensorFlip_same_axis,takeBits_flip hk j hj]
    unfold boxMean normalizedMean
    rw [cellMass,cellMass]
    congr 1
    let c:=takeBits hk (a i)
    let g: (Fin n→ℝ)→E:=fun z=>f (coordInsert i (dyadicLeft c) z)
    have H(b:TensorBits (n+1) N):(∫x in bitBox b,axisLocal f i c x)=
          dyadicLength N • ∫z in rectangle (fun l=>dyadicCell (b (i.succAbove l))),g z:=by
      change (∫x in rectangle (fun j=>dyadicCell (b j)),axisLocal f i c x)=_
      rw [rectangle_coordinate_independent (fun j=>dyadicCell (b j)) (fun _=>measurableSet_Ioc) i
        (continuous_bitBox_integrable (axisLocal_continuous hf i c) b) g (axisLocal_coordInsert f i c),
        dyadicCell_measure,ENNReal.toReal_ofReal (dyadicLength_pos N).le]
    rw [H,H]
    simp_rw [tensorFlip_other_axis i _ j (Fin.succAbove_ne _ _)]

end
end R529
