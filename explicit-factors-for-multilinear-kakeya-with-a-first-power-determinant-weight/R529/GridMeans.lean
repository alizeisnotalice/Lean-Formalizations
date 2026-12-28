module
public import R529.IntegralMean

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset
open scoped BigOperators Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def closedUnitCube (n:ℕ):Set (Fin n→ℝ):=Set.Icc (fun _=>0) (fun _=>1)

lemma closedUnitCube_compact (n:ℕ):IsCompact (closedUnitCube n):=isCompact_Icc
lemma unitCube_subset_closed (n:ℕ):unitCube n⊆closedUnitCube n:=by
  intro x hx
  exact ⟨fun i=>(hx i (mem_univ _)).1.le,fun i=>(hx i (mem_univ _)).2⟩

lemma continuous_unitCube_integrable {n:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f):
    IntegrableOn f (unitCube n) volume:=
  (hf.continuousOn.integrableOn_compact (closedUnitCube_compact n)).mono_set (unitCube_subset_closed n)

lemma continuous_bitBox_integrable {n N:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f)(a:TensorBits n N):
    IntegrableOn f (bitBox a) volume:=
  (continuous_unitCube_integrable hf).mono_set (bitBox_subset a)

lemma integral_bitBoxes {n N:ℕ}{f:(Fin n→ℝ)→E}(hf:IntegrableOn f (unitCube n) volume):
    (∫x in unitCube n,f x)=∑a:TensorBits n N,∫x in bitBox a,f x:=by
  rw [←bitBox_cover n N]
  exact integral_iUnion_fintype bitBox_measurable bitBox_disjoint (fun a=>hf.mono_set (bitBox_subset a))

def boxMean {n N:ℕ}(f:(Fin n→ℝ)→E)(a:TensorBits n N):E:=
  normalizedMean (volume.restrict (bitBox a)) f

lemma cellMass {n N:ℕ}(a:TensorBits n N):
    ((volume:Measure (Fin n→ℝ)).restrict (bitBox a) Set.univ).toReal=(dyadicLength N)^n:=by
  rw [Measure.restrict_apply_univ,bitBox_volume,ENNReal.toReal_ofReal (pow_nonneg (dyadicLength_pos N).le n)]

lemma boxMean_mass {n N:ℕ}(f:(Fin n→ℝ)→E)(a:TensorBits n N):
    (dyadicLength N)^n • boxMean f a=∫x in bitBox a,f x:=by
  rw [←cellMass a,boxMean]
  exact normalizedMean_integral _ (by rw [cellMass];exact pow_pos (dyadicLength_pos N) n) _

lemma boxMean_norm {n N:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f)
    (hUnit:∀x∈closedUnitCube n,‖f x‖=1)(a:TensorBits n N):‖boxMean f a‖≤1:=by
  have hfin:IsFiniteMeasure ((volume:Measure (Fin n→ℝ)).restrict (bitBox a)):=by
    constructor;rw [Measure.restrict_apply_univ,bitBox_volume];exact ENNReal.ofReal_lt_top
  letI:=hfin
  apply normalizedMean_norm_le _ (by rw [cellMass];exact pow_pos (dyadicLength_pos N) n) (continuous_bitBox_integrable hf a)
  filter_upwards [ae_restrict_mem (bitBox_measurable a)] with x hx
  rw [hUnit x (unitCube_subset_closed n (bitBox_subset a hx))]

def boxCorner {n N:ℕ}(a:TensorBits n N):Fin n→ℝ:=fun i=>dyadicLeft (a i)

lemma boxCorner_mem {n N:ℕ}(a:TensorBits n N):boxCorner a∈closedUnitCube n:=by
  constructor
  · exact fun i=>(dyadicLeft_bounds (a i)).1
  · intro i
    dsimp [boxCorner]
    linarith [(dyadicLeft_bounds (a i)).2,dyadicLength_pos N]

lemma box_dist_corner {n N:ℕ}(a:TensorBits n N){x:Fin n→ℝ}(hx:x∈bitBox a):
    dist x (boxCorner a)≤dyadicLength N:=by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (dyadicLength_pos N).le]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  have H:=hx i (mem_univ _)
  change dyadicLeft (a i)<x i ∧ x i≤dyadicLeft (a i)+dyadicLength N at H
  exact abs_le.mpr ⟨by dsimp [boxCorner];linarith [H.1,dyadicLength_pos N],by dsimp [boxCorner];linarith [H.2]⟩

/-- Some arbitrarily fine dyadic stage captures at least half the unit L²
mass, by actual uniform continuity and positivity of each cell. -/
theorem boxMean_mass_large {n:ℕ}{f:(Fin n→ℝ)→E}(hf:Continuous f)
    (hUnit:∀x∈closedUnitCube n,‖f x‖=1)(N₀:ℕ):
    ∃N≥N₀,1/2≤(Fintype.card (TensorBits n N):ℝ)⁻¹*∑a:TensorBits n N,‖boxMean f a‖^2:=by
  have huc:= (Metric.uniformContinuousOn_iff.mp ((closedUnitCube_compact n).uniformContinuousOn_of_continuous
    hf.continuousOn)) (1/4) (by norm_num)
  obtain ⟨δ,hδ,hδu⟩:=huc
  have ht:Tendsto dyadicLength atTop (𝓝 0):=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (ht.eventually (Iio_mem_nhds hδ))
  let M:=max N N₀
  have hM:dyadicLength M<δ:=hN M (le_max_left _ _)
  refine ⟨M,le_max_right _ _,?_⟩
  have hsmall (a:TensorBits n M):‖boxMean f a-f (boxCorner a)‖≤1/4:=by
    let μ:Measure (Fin n→ℝ):=volume.restrict (bitBox a)
    letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ,bitBox_volume];exact ENNReal.ofReal_lt_top⟩
    have hμ:0<(μ Set.univ).toReal:=by dsimp [μ];rw [cellMass];exact pow_pos (dyadicLength_pos M) n
    rw [boxMean,← normalizedMean_sub_const μ hμ (continuous_bitBox_integrable hf a)]
    apply normalizedMean_norm_le μ hμ ((continuous_bitBox_integrable hf a).sub (integrable_const _))
    filter_upwards [ae_restrict_mem (bitBox_measurable a)] with x hx
    change ‖f x-f (boxCorner a)‖≤1/4
    rw [←dist_eq_norm]
    exact (hδu x (unitCube_subset_closed n (bitBox_subset a hx)) (boxCorner a)
      (boxCorner_mem a) ((box_dist_corner a hx).trans_lt hM)).le
  have hlarge (a:TensorBits n M):3/4≤‖boxMean f a‖:=by
    have h:= norm_sub_norm_le (f (boxCorner a)) (boxMean f a)
    rw [hUnit _ (boxCorner_mem a),norm_sub_rev] at h
    linarith [hsmall a]
  have hcard:(0:ℝ)<Fintype.card (TensorBits n M):=by exact_mod_cast Fintype.card_pos
  calc
    _≤(Fintype.card (TensorBits n M):ℝ)⁻¹*∑a:TensorBits n M,(9/16:ℝ):=by
      rw [sum_const,nsmul_eq_mul,Finset.card_univ];field_simp [hcard.ne'];linarith
    _≤_:=mul_le_mul_of_nonneg_left (sum_le_sum (fun a _=>by nlinarith [hlarge a,norm_nonneg (boxMean f a)])) (by positivity)

end
end R529
