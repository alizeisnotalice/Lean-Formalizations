module
public import R529.GridNormalize
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000

variable {n:ℕ}

structure Residual (n:ℕ) where
  value:Coord n→ℝ
  integrable:Integrable value volume
  nonneg:∀x,0≤value x

def residualStep (hn:0<n)(r:Residual n):StepDensity n×ℝ:=
  let h:=actual_residual_step hn r.value r.integrable r.nonneg
  (Classical.choose h,Classical.choose (Classical.choose_spec h))

lemma residualStep_spec (hn:0<n)(r:Residual n):
    let P:=(residualStep hn r).1
    let a:=(residualStep hn r).2
    0≤a ∧ a≤∫x,r.value x ∧ (∫x,max (r.value x-a*P.value x) 0)≤((2:ℝ)^n)⁻¹*(∫x,r.value x):=
  Classical.choose_spec (Classical.choose_spec (actual_residual_step hn r.value r.integrable r.nonneg))

def residualNext (hn:0<n)(r:Residual n):Residual n where
  value x:=max (r.value x-(residualStep hn r).2*(residualStep hn r).1.value x) 0
  nonneg x:=le_max_right _ _
  integrable:=by
    let f:=fun x=>r.value x-(residualStep hn r).2*(residualStep hn r).1.value x
    have hf:Integrable f volume:=r.integrable.sub ((residualStep hn r).1.value_integrable.const_mul _)
    apply Integrable.mono' hf.abs ((hf.aemeasurable.max aemeasurable_const).aestronglyMeasurable)
    filter_upwards with x
    change ‖max (f x) 0‖≤|f x|
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)

def residualSequence (hn:0<n)(r:Residual n):ℕ→Residual n
  | 0=>r
  | k+1=>residualNext hn (residualSequence hn r k)

lemma residualSequence_succ (hn:0<n)(r:Residual n)(k:ℕ):
    residualSequence hn r (k+1)=residualNext hn (residualSequence hn r k):=rfl

def densitySteps (hn:0<n)(r:Residual n)(k:ℕ):StepDensity n:=
  (residualStep hn (residualSequence hn r k)).1

def densityWeights (hn:0<n)(r:Residual n)(k:ℕ):ℝ:=
  (residualStep hn (residualSequence hn r k)).2

lemma densityWeights_nonneg (hn:0<n)(r:Residual n)(k:ℕ):0≤densityWeights hn r k:=
  (residualStep_spec hn (residualSequence hn r k)).1

lemma residualSequence_mass (hn:0<n)(r:Residual n)(hr:∫x,r.value x=1)(k:ℕ):
    (∫x,(residualSequence hn r k).value x)≤(((2:ℝ)^n)⁻¹)^k:=by
  induction k with
  | zero=>simpa [residualSequence] using hr.le
  | succ k ih=>
    change (∫x,(residualSequence hn r (k+1)).value x)≤_
    rw [residualSequence_succ]
    calc
      _≤((2:ℝ)^n)⁻¹*(∫x,(residualSequence hn r k).value x):=
        (residualStep_spec hn (residualSequence hn r k)).2.2
      _≤_:=by rw [pow_succ,mul_comm];exact mul_le_mul_of_nonneg_right ih (by positivity)

lemma densityWeights_geometric (hn:0<n)(r:Residual n)(hr:∫x,r.value x=1)(k:ℕ):
    densityWeights hn r k≤((1/2:ℝ)^k)^n:=by
  have H: densityWeights hn r k≤∫x,(residualSequence hn r k).value x:=
    (residualStep_spec hn (residualSequence hn r k)).2.1
  apply H.trans
  have H:=residualSequence_mass hn r hr k
  simpa only [one_div,←inv_pow,←pow_mul,Nat.mul_comm n k] using H

lemma residualSequence_cover (hn:0<n)(r:Residual n)(x:Coord n)(k:ℕ):
    r.value x≤(∑i∈range k,densityWeights hn r i*(densitySteps hn r i).value x)+(residualSequence hn r k).value x:=by
  induction k with
  | zero=>simp [residualSequence]
  | succ k ih=>
    rw [sum_range_succ,residualSequence_succ]
    have H: (residualSequence hn r k).value x≤densityWeights hn r k*(densitySteps hn r k).value x+
        (residualNext hn (residualSequence hn r k)).value x:=by
      have h: (residualSequence hn r k).value x-densityWeights hn r k*(densitySteps hn r k).value x≤
          (residualNext hn (residualSequence hn r k)).value x:=le_max_left _ _
      linarith
    linarith only [ih,H]

lemma residualSequence_inf_zero (hn:0<n)(r:Residual n)(hr:∫x,r.value x=1):
    ∀ᵐx ∂(volume:Measure (Coord n)),(⨅k:ℕ,ENNReal.ofReal ((residualSequence hn r k).value x))=0:=by
  let F:ℕ→Coord n→ℝ≥0∞:=fun k x=>ENNReal.ofReal ((residualSequence hn r k).value x)
  have hm(k:ℕ):AEMeasurable (F k) volume:=ENNReal.measurable_ofReal.comp_aemeasurable (residualSequence hn r k).integrable.aemeasurable
  have hInf:AEMeasurable (fun x=>⨅k,F k x) volume:=AEMeasurable.iInf hm
  have hmass(k:ℕ):(∫⁻x,F k x)≤ENNReal.ofReal ((((2:ℝ)^n)⁻¹)^k):=by
    rw [←ofReal_integral_eq_lintegral_ofReal (residualSequence hn r k).integrable
      (Eventually.of_forall (residualSequence hn r k).nonneg)]
    exact ENNReal.ofReal_le_ofReal (residualSequence_mass hn r hr k)
  have ht:Tendsto (fun k:ℕ=>ENNReal.ofReal ((((2:ℝ)^n)⁻¹)^k)) atTop (𝓝 0):=by
    have hlt:((2:ℝ)^n)⁻¹<1:=inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hn.ne')
    have H:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt)
    simpa [Function.comp_def] using H
  have hzero:(∫⁻x,⨅k,F k x)=0:=by
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    intro k
    exact (lintegral_mono (fun x=>iInf_le (fun j=>F j x) k)).trans (hmass k)
  exact (lintegral_eq_zero_iff' hInf).mp hzero

/-- True countable nonnegative finite-step covering of any probability
density, with geometric mass budget independent of the chosen steps. -/
theorem actual_density_cover (hn:0<n)(r:Residual n)(hr:∫x,r.value x=1):
    ∀ᵐx ∂(volume:Measure (Coord n)),ENNReal.ofReal (r.value x)≤
      ∑'k:ℕ,(ENNReal.ofReal ((1/2:ℝ)^k))^n*ENNReal.ofReal ((densitySteps hn r k).value x):=by
  filter_upwards [residualSequence_inf_zero hn r hr] with x hx
  let S:ℝ≥0∞:=∑'k:ℕ,(ENNReal.ofReal ((1/2:ℝ)^k))^n*ENNReal.ofReal ((densitySteps hn r k).value x)
  have hbound(k:ℕ):ENNReal.ofReal (r.value x)≤S+ENNReal.ofReal ((residualSequence hn r k).value x):=by
    have hN(i:ℕ):0≤densityWeights hn r i*(densitySteps hn r i).value x:=
      mul_nonneg (densityWeights_nonneg hn r i) ((densitySteps hn r i).value_nonneg x)
    have h:=ENNReal.ofReal_le_ofReal (residualSequence_cover hn r x k)
    rw [ENNReal.ofReal_add (sum_nonneg fun i _=>hN i) ((residualSequence hn r k).nonneg x),ENNReal.ofReal_sum_of_nonneg (fun i _=>hN i)] at h
    apply h.trans (add_le_add ?_ le_rfl)
    calc
      _≤∑i∈range k,(ENNReal.ofReal ((1/2:ℝ)^i))^n*ENNReal.ofReal ((densitySteps hn r i).value x):=by
        apply sum_le_sum
        intro i hi
        rw [ENNReal.ofReal_mul (densityWeights_nonneg hn r i),←ENNReal.ofReal_pow (by positivity)]
        gcongr;exact densityWeights_geometric hn r hr i
      _≤S:=ENNReal.sum_le_tsum _
  have H:ENNReal.ofReal (r.value x)≤⨅k:ℕ,(S+ENNReal.ofReal ((residualSequence hn r k).value x)):=le_iInf hbound
  rw [←ENNReal.add_iInf] at H
  rw [hx,add_zero] at H
  exact H

end
end R529
