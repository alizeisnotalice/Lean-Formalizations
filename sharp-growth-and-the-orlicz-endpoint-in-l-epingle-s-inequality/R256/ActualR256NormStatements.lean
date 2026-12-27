module

public import R256.ActualGundyGoodSets
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import R256.ActualBinaryPathLux
public import R256.ActualNorms

/-! ## R256.ActualConditionalInner -/

@[expose] public section

/-! True bounded adapted Hilbert test pullout under Bochner conditional
expectation, proven by bounded simple-function approximation and
genuine set integrals. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal InnerProductSpace BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_inner_integrable_bdd (μ : @Measure Ω m0)
    (v g : Ω→H) (hv : AEStronglyMeasurable v μ) (hg : Integrable g μ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ,‖v x‖≤B) :
    Integrable (fun x=>⟪v x,g x⟫_ℝ) μ := by
  apply (hg.norm.const_mul B).mono' (hv.inner hg.aestronglyMeasurable)
  filter_upwards [hB] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem actual_condExp_integral_inner_simple (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (v : @SimpleFunc Ω m H) (g : Ω→H) (hg : Integrable g μ) :
    (∫ x,⟪v x,μ[g|m] x⟫_ℝ ∂μ)=∫ x,⟪v x,g x⟫_ℝ ∂μ := by
  let cv : Ω→H := @SimpleFunc.toFun Ω m H v
  let R := @SimpleFunc.range Ω H m v
  have hset (c:H) : MeasurableSet[m] (cv ⁻¹' {c}) := @SimpleFunc.measurableSet_preimage Ω H m v _
  have hEq (h : Ω→H) (x:Ω) :
      ⟪cv x,h x⟫_ℝ=∑ c∈R,(cv ⁻¹' {c}).indicator (fun x=>⟪c,h x⟫_ℝ) x := by
    rw [Finset.sum_eq_single (cv x)]
    · simp
    · intro c hc hne
      have hh : x∉cv ⁻¹' {c} := by intro hh; exact hne (Eq.symm hh)
      simp [hh]
    · intro hc
      exact False.elim (hc (@SimpleFunc.mem_range_self Ω H m v x))
  have hInt (h : Ω→H) (hh : Integrable h μ) (c:H) :
      Integrable ((cv ⁻¹' {c}).indicator (fun x=>⟪c,h x⟫_ℝ)) μ :=
    ((innerSL ℝ c).integrable_comp hh).indicator (hm _ (hset c))
  change (∫ x,⟪cv x,μ[g|m] x⟫_ℝ ∂μ)=∫ x,⟪cv x,g x⟫_ℝ ∂μ
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun c _=>hInt _ integrable_condExp c),
      integral_finsetSum _ (fun c _=>hInt _ hg c)]
  apply Finset.sum_congr rfl
  intro c _
  rw [integral_indicator (hm _ (hset c)),integral_indicator (hm _ (hset c))]
  change (∫ x in cv ⁻¹' {c},(innerSL ℝ c) (μ[g|m] x) ∂μ)=
    ∫ x in cv ⁻¹' {c},(innerSL ℝ c) (g x) ∂μ
  rw [(innerSL ℝ c).integral_comp_comm integrable_condExp.integrableOn,
    (innerSL ℝ c).integral_comp_comm hg.integrableOn,setIntegral_condExp hm hg (hset c)]

/-- Bounded test pullout, with only a.e. norm bound on the actual
adapted vector; no independence assumption between the vector and
the conditional sample. -/
theorem actual_condExp_integral_inner_bdd (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (v g : Ω→H) (hv : StronglyMeasurable[m] v) (hg : Integrable g μ)
    {B:ℝ} (hB : 0≤B) (hvb : ∀ᵐ x ∂μ,‖v x‖≤B) :
    (∫ x,⟪v x,μ[g|m] x⟫_ℝ ∂μ)=∫ x,⟪v x,g x⟫_ℝ ∂μ := by
  let V := hv.approxBounded B
  have hV (n:ℕ) := StronglyMeasurable.norm_approxBounded_le hv hB n
  have hlim := StronglyMeasurable.tendsto_approxBounded_ae hv hvb
  have hConv (h : Ω→H) (hh : Integrable h μ) :
      Tendsto (fun n=>∫ x,⟪V n x,h x⟫_ℝ ∂μ) atTop (𝓝 (∫ x,⟪v x,h x⟫_ℝ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x=>B*‖h x‖)
    · intro n
      exact ((V n).stronglyMeasurable.mono hm).aestronglyMeasurable.inner hh.aestronglyMeasurable
    · exact hh.norm.const_mul B
    · intro n
      exact Eventually.of_forall (fun x=>(norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hV n x) (norm_nonneg _)))
    · filter_upwards [hlim] with x hx
      exact hx.inner tendsto_const_nhds
  have h1 := hConv (μ[g|m]) integrable_condExp
  have h2 := hConv g hg
  have he (n:ℕ) := actual_condExp_integral_inner_simple μ hm (V n) g hg
  simp_rw [he] at h1
  exact tendsto_nhds_unique h1 h2

end
end R256.Actual

end

/-! ## R256.ActualGundyIncrements -/

@[expose] public section

/-! Genuine Gundy corrected good increments on the original
conditionally expected martingale. All bounds are actual integrals. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H]

def gundyDiff (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (k:ℕ) : Ω→H :=
  fun x=>μ[f|filt (k+1)] x-μ[f|filt k] x

def gundyClipped (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) : Ω→H :=
  (gundyGood μ filt f a (k+1)).indicator (gundyDiff μ filt f k)

def gundyComp (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) : Ω→H :=
  μ[gundyClipped μ filt f a k|filt k]

def gundyGoodInc (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) : Ω→H :=
  fun x=>gundyClipped μ filt f a k x-gundyComp μ filt f a k x

theorem gundyDiff_integrable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (k:ℕ) :
    Integrable (gundyDiff μ filt f k) μ := integrable_condExp.sub integrable_condExp

theorem gundyDiff_condExp_zero (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0) (f : Ω→H) (k:ℕ) :
    μ[gundyDiff μ filt f k|filt k]=ᵐ[μ] 0 := by
  unfold gundyDiff
  refine (condExp_sub integrable_condExp integrable_condExp _).trans ?_
  filter_upwards [condExp_condExp_of_le (μ:=μ) (f:=f) (filt.mono (Nat.le_succ k)) (filt.le (k+1)),
    condExp_condExp_of_le (μ:=μ) (f:=f) (le_rfl : filt k≤filt k) (filt.le k)] with x hx hy
  simp [hx,hy]

theorem gundyClipped_integrable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) :
    Integrable (gundyClipped μ filt f a k) μ := (gundyDiff_integrable μ filt f k).indicator
      ((filt.le (k+1)) _ (gundyGood_measurable μ filt f a (k+1)))

theorem gundyClipped_stronglyMeasurable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) :
    StronglyMeasurable[filt (k+1)] (gundyClipped μ filt f a k) := by
  exact (stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (filt.mono (Nat.le_succ k)))).indicator
    (gundyGood_measurable μ filt f a (k+1))

theorem gundyClipped_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    ∀ᵐ x ∂μ,‖gundyClipped μ filt f a k x‖≤2*a := by
  filter_upwards [actual_hilbert_condExp_norm_le μ (filt.le (k+1)) f hf,
    actual_hilbert_condExp_norm_le μ (filt.le k) f hf] with x h1 h2
  by_cases hx : x∈gundyGood μ filt f a (k+1)
  · rw [gundyClipped,indicator_of_mem hx]
    exact (norm_sub_le _ _).trans (by linarith [h1.trans (hx (k+1) le_rfl),h2.trans (hx k (Nat.le_succ k))])
  · rw [gundyClipped,indicator_of_notMem hx,norm_zero]
    positivity

theorem gundyComp_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    ∀ᵐ x ∂μ,‖gundyComp μ filt f a k x‖≤2*a := by
  have hi := gundyClipped_integrable μ filt f a k
  have h1 := actual_hilbert_condExp_norm_le μ (filt.le k) _ hi
  have h2 := condExp_mono (m:=filt k) hi.norm (integrable_const (2*a)) (gundyClipped_ae_bdd μ filt f hf ha k)
  rw [condExp_const (filt.le k)] at h2
  filter_upwards [h1,h2] with x hx hy using hx.trans hy

theorem gundyGoodInc_condExp_zero (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (k:ℕ) :
    μ[gundyGoodInc μ filt f a k|filt k]=ᵐ[μ] 0 := by
  unfold gundyGoodInc gundyComp
  refine (condExp_sub (gundyClipped_integrable μ filt f a k) integrable_condExp _).trans ?_
  filter_upwards [condExp_condExp_of_le (μ:=μ) (f:=gundyClipped μ filt f a k) (le_rfl : filt k≤filt k) (filt.le k)] with x hx
  simp [hx]

theorem gundyGoodInc_integrable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) :
    Integrable (gundyGoodInc μ filt f a k) μ :=
  (gundyClipped_integrable μ filt f a k).sub integrable_condExp

theorem gundyGoodInc_stronglyMeasurable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (k:ℕ) :
    StronglyMeasurable[filt (k+1)] (gundyGoodInc μ filt f a k) :=
  (gundyClipped_stronglyMeasurable μ filt f a k).sub (stronglyMeasurable_condExp.mono (filt.mono (Nat.le_succ k)))

theorem gundyGoodInc_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    ∀ᵐ x ∂μ,‖gundyGoodInc μ filt f a k x‖≤4*a := by
  filter_upwards [gundyClipped_ae_bdd μ filt f hf ha k,gundyComp_ae_bdd μ filt f hf ha k] with x hx hy
  exact (norm_sub_le _ _).trans (by linarith)

theorem gundyComp_eq_neg_cross (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (k:ℕ) :
    gundyComp μ filt f a k=ᵐ[μ]
      fun x=>-(μ[(gundyCross μ filt f a k).indicator (gundyDiff μ filt f k)|filt k] x) := by
  let A := gundyGood μ filt f a
  let d := gundyDiff μ filt f k
  let b := A k
  let D := gundyCross μ filt f a k
  have hD : MeasurableSet D := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
  have hsum : b.indicator d=gundyClipped μ filt f a k+D.indicator d := by
    funext x
    by_cases h1 : x∈b
    · by_cases h2 : x∈A (k+1)
      · have hD' : x∉D := fun hx=>hx.2 h2
        simp [gundyClipped,h1,h2,hD',b,A,d]
      · have hD' : x∈D := ⟨h1,h2⟩
        simp [gundyClipped,h1,h2,hD',b,A,d]
    · have h2 : x∉A (k+1) := fun hx=>h1 (gundyGood_antitone μ filt f a (Nat.le_succ k) hx)
      have hD' : x∉D := fun hx=>h1 hx.1
      simp [gundyClipped,h1,h2,hD',b,A,d]
  have H := condExp_indicator (μ:=μ) (gundyDiff_integrable μ filt f k) (gundyGood_measurable μ filt f a k)
  change μ[b.indicator d|filt k]=ᵐ[μ] b.indicator μ[d|filt k] at H
  rw [hsum] at H
  have H' := condExp_add (gundyClipped_integrable μ filt f a k) ((gundyDiff_integrable μ filt f k).indicator hD) (filt k)
  filter_upwards [H.symm.trans H',gundyDiff_condExp_zero μ filt f k] with x hx hy
  change μ[d|filt k] x=0 at hy
  have hzero : b.indicator μ[d|filt k] x=0 := by by_cases hb : x∈b <;> simp [hb,hy]
  rw [hzero] at hx
  change 0=gundyComp μ filt f a k x+μ[D.indicator d|filt k] x at hx
  exact eq_neg_of_add_eq_zero_left hx.symm

theorem gundyComp_L1_budget (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    (∑ k ∈ Finset.range N,∫ x,‖gundyComp μ filt f a k x‖ ∂μ)≤2*∫ x,‖f x‖ ∂μ := by
  have H (k:ℕ) : (∫ x,‖gundyComp μ filt f a k x‖ ∂μ)≤
      ∫ x in gundyCross μ filt f a k,‖gundyDiff μ filt f k x‖ ∂μ := by
    let D := gundyCross μ filt f a k
    let d := gundyDiff μ filt f k
    have hD := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
    have hi := (gundyDiff_integrable μ filt f k).indicator hD
    have h1 := actual_hilbert_condExp_norm_le μ (filt.le k) _ hi
    have h2 := gundyComp_eq_neg_cross μ filt f a k
    calc
      _ = ∫ x,‖μ[D.indicator d|filt k] x‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [h2] with x hx
        rw [hx,norm_neg]
      _ ≤ ∫ x,μ[fun x=>‖D.indicator d x‖|filt k] x ∂μ := integral_mono_ae integrable_condExp.norm integrable_condExp h1
      _ = _ := by
        rw [integral_condExp (filt.le k)]
        simp_rw [norm_indicator_eq_indicator_norm]
        rw [integral_indicator hD]
  exact (Finset.sum_le_sum (fun k _=>H k)).trans (gundyCross_jump_budget μ filt f hf ha N)

end
end R256.Actual

end

/-! ## R256.ActualGundyEnergy -/

@[expose] public section

/-! Genuine discrete Gundy good-increment quadratic energy. Uses the
actual adapted bounded inner test and an exact pathwise energy ledger.
No quadratic-variation or continuous stochastic calculus is assumed. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H]

theorem actual_sq_integrable_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω→H)
    (hv : AEStronglyMeasurable v μ) {a:ℝ} (hB : ∀ᵐ x ∂μ,‖v x‖≤a) :
    Integrable (fun x=>‖v x‖^2) μ := by
  apply (integrable_const (a^2)).mono' (hv.norm.pow 2)
  filter_upwards [hB] with x hx
  change ‖‖v x‖^2‖≤a^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (v x)]

def gundyBoundedValue (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) : Ω→H :=
  (gundyGood μ filt f a k).indicator (μ[f|filt k])

theorem gundyBoundedValue_stronglyMeasurable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) :
    StronglyMeasurable[filt k] (gundyBoundedValue μ filt f a k) :=
  stronglyMeasurable_condExp.indicator (gundyGood_measurable μ filt f a k)

theorem gundyBoundedValue_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    ∀ᵐ x ∂μ,‖gundyBoundedValue μ filt f a k x‖≤a := by
  filter_upwards [actual_hilbert_condExp_norm_le μ (filt.le k) f hf] with x hx
  by_cases H : x∈gundyGood μ filt f a k
  · rw [gundyBoundedValue,indicator_of_mem H]
    exact hx.trans (H k le_rfl)
  · simp [gundyBoundedValue,H,ha]

theorem gundyClipped_energy_step (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    (∫ x,‖gundyClipped μ filt f a k x‖^2 ∂μ)≤
      (∫ x,‖gundyBoundedValue μ filt f a (k+1) x‖^2 ∂μ)-
      (∫ x,‖gundyBoundedValue μ filt f a k x‖^2 ∂μ)
      +a^2*(μ (gundyCross μ filt f a k)).toReal
      +2*a*(∫ x in gundyCross μ filt f a k,‖gundyDiff μ filt f k x‖ ∂μ) := by
  let A := gundyGood μ filt f a
  let D := gundyCross μ filt f a k
  let M := fun t=>μ[f|filt t]
  let d := gundyDiff μ filt f k
  let P := fun t x=>‖gundyBoundedValue μ filt f a t x‖^2
  let v := gundyBoundedValue μ filt f a k
  let z := gundyClipped μ filt f a k
  have hD : MeasurableSet D := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
  have hpi (t:ℕ) : Integrable (P t) μ := actual_sq_integrable_bdd μ _
    ((gundyBoundedValue_stronglyMeasurable μ filt f a t).mono (filt.le t)).aestronglyMeasurable
    (gundyBoundedValue_ae_bdd μ filt f hf ha t)
  have hzi : Integrable (fun x=>‖z x‖^2) μ := actual_sq_integrable_bdd μ _
    ((gundyClipped_stronglyMeasurable μ filt f a k).mono (filt.le (k+1))).aestronglyMeasurable
    (gundyClipped_ae_bdd μ filt f hf ha k)
  have hdi : Integrable d μ := gundyDiff_integrable μ filt f k
  have hvi := (gundyBoundedValue_stronglyMeasurable μ filt f a k)
  have hvb := gundyBoundedValue_ae_bdd μ filt f hf ha k
  have hinneri := actual_inner_integrable_bdd μ v d (hvi.mono (filt.le k)).aestronglyMeasurable hdi hvb
  have hinner := actual_condExp_integral_inner_bdd μ (filt.le k) v d hvi hdi ha hvb
  have hinner0 : (∫ x,⟪v x,d x⟫_ℝ ∂μ)=0 := by
    rw [←hinner]
    have H := gundyDiff_condExp_zero μ filt f k
    rw [←integral_zero Ω (μ:=μ) (G:=ℝ)]
    apply integral_congr_ae
    filter_upwards [H] with x hx
    change μ[d|filt k] x=0 at hx
    rw [hx,inner_zero_right]
  have hpoint : ∀ᵐ x ∂μ,‖z x‖^2≤P (k+1) x-P k x+D.indicator (fun x=>a^2+2*a*‖d x‖) x-2*⟪v x,d x⟫_ℝ := by
    filter_upwards [hvb] with x hvx
    by_cases H1 : x∈A k
    · by_cases H2 : x∈A (k+1)
      · have HD : x∉D := fun h=>h.2 H2
        simp only [z,gundyClipped,show x∈gundyGood μ filt f a (k+1) from H2,indicator_of_mem,
          P,gundyBoundedValue,show x∈gundyGood μ filt f a k from H1,
          indicator_of_notMem HD,v,indicator_of_mem]
        change ‖d x‖^2≤‖M (k+1) x‖^2-‖M k x‖^2+0-2*⟪M k x,d x⟫_ℝ
        have He : M (k+1) x=M k x+d x := by dsimp [M,d,gundyDiff]; abel
        nth_rewrite 1 [He]
        rw [norm_add_sq_real]
        linarith
      · have HD : x∈D := ⟨H1,H2⟩
        have hM : ‖M k x‖≤a := by simpa [v,gundyBoundedValue,show x∈gundyGood μ filt f a k from H1] using hvx
        have H := (real_inner_le_norm (M k x) (d x)).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
        simp only [z,gundyClipped,indicator_of_notMem (show x∉gundyGood μ filt f a (k+1) from H2),
          P,gundyBoundedValue,show x∈gundyGood μ filt f a k from H1,indicator_of_mem HD,indicator_of_mem,
          v,indicator_of_mem,norm_zero]
        change (0:ℝ)^2≤0^2-‖M k x‖^2+(a^2+2*a*‖d x‖)-2*⟪M k x,d x⟫_ℝ
        nlinarith [norm_nonneg (M k x)]
    · have H2 : x∉A (k+1) := fun hx=>H1 (gundyGood_antitone μ filt f a (Nat.le_succ k) hx)
      have HD : x∉D := fun hx=>H1 hx.1
      simp [z,P,v,gundyClipped,gundyBoundedValue,show x∉gundyGood μ filt f a (k+1) from H2,
        show x∉gundyGood μ filt f a k from H1,HD,inner_zero_left]
  have hrighti : Integrable (fun x=>P (k+1) x-P k x+D.indicator (fun x=>a^2+2*a*‖d x‖) x-2*⟪v x,d x⟫_ℝ) μ :=
    (((hpi (k+1)).sub (hpi k)).add
      (((integrable_const (a^2)).add (hdi.norm.const_mul (2*a))).indicator hD)).sub
      (hinneri.const_mul 2)
  have HH := integral_mono_ae hzi hrighti hpoint
  have hDint : Integrable (D.indicator (fun x=>a^2+2*a*‖d x‖)) μ :=
    ((integrable_const (a^2)).add (hdi.norm.const_mul (2*a))).indicator hD
  rw [integral_sub (f:=fun x=>P (k+1) x-P k x+D.indicator (fun x=>a^2+2*a*‖d x‖) x)
        (g:=fun x=>2*⟪v x,d x⟫_ℝ) (((hpi (k+1)).sub (hpi k)).add (((integrable_const (a^2)).add (hdi.norm.const_mul (2*a))).indicator hD))
      (hinneri.const_mul 2),
    integral_add (f:=fun x=>P (k+1) x-P k x) ((hpi (k+1)).sub (hpi k)) hDint,
    integral_sub (hpi (k+1)) (hpi k),integral_indicator hD,integral_const_mul,hinner0,mul_zero,sub_zero,
    integral_add (μ:=μ.restrict D) (integrable_const (a^2)) (hdi.norm.const_mul (2*a)).integrableOn,
    integral_const_mul,setIntegral_const] at HH
  simpa [measureReal_def,smul_eq_mul,mul_comm,add_assoc] using HH

theorem gundyComp_corrected_energy (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    (∫ x,‖gundyGoodInc μ filt f a k x‖^2 ∂μ)≤∫ x,‖gundyClipped μ filt f a k x‖^2 ∂μ := by
  let u := gundyClipped μ filt f a k
  let v := gundyComp μ filt f a k
  have hu := gundyClipped_integrable μ filt f a k
  have hv : Integrable v μ := integrable_condExp
  have hub := gundyClipped_ae_bdd μ filt f hf ha k
  have hvb := gundyComp_ae_bdd μ filt f hf ha k
  have hvm : StronglyMeasurable[filt k] v := stronglyMeasurable_condExp
  have hinneri := actual_inner_integrable_bdd μ v u (hvm.mono (filt.le k)).aestronglyMeasurable hu hvb
  have hinner := actual_condExp_integral_inner_bdd μ (filt.le k) v u hvm hu (by positivity : 0≤2*a) hvb
  have H : (∫ x,⟪u x,v x⟫_ℝ ∂μ)=∫ x,‖v x‖^2 ∂μ := by
    calc
      _ = ∫ x,⟪v x,u x⟫_ℝ ∂μ := integral_congr_ae (Eventually.of_forall (fun x=>real_inner_comm _ _))
      _ = ∫ x,⟪v x,μ[u|filt k] x⟫_ℝ ∂μ := hinner.symm
      _ = _ := integral_congr_ae (Eventually.of_forall (fun x=>real_inner_self_eq_norm_sq _))
  have hui := actual_sq_integrable_bdd μ _ hu.aestronglyMeasurable hub
  have hvi := actual_sq_integrable_bdd μ _ hv.aestronglyMeasurable hvb
  change (∫ x,‖u x-v x‖^2 ∂μ)≤_
  simp_rw [norm_sub_sq_real]
  have hii : Integrable (fun x=>⟪u x,v x⟫_ℝ) μ := by simpa [real_inner_comm] using hinneri
  rw [integral_add (f:=fun x=>‖u x‖^2-2*⟪u x,v x⟫_ℝ) (hui.sub (hii.const_mul 2)) hvi,
    integral_sub (f:=fun x=>‖u x‖^2) (g:=fun x=>2*⟪u x,v x⟫_ℝ) hui (hii.const_mul 2),
    integral_const_mul,H]
  have hnon : 0≤∫ x,‖v x‖^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  nlinarith

/-- Sum of true corrected good-increment energies, with terminal
conditional norm and crossing measures paid once. -/
theorem actual_gundy_good_energy (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    (∑ k ∈ Finset.range N,∫ x,‖gundyGoodInc μ filt f a k x‖^2 ∂μ)≤6*a*∫ x,‖f x‖ ∂μ := by
  let D := gundyCross μ filt f a
  let A := gundyGood μ filt f a
  let P := fun t=>∫ x,‖gundyBoundedValue μ filt f a t x‖^2 ∂μ
  let I := ∫ x,‖f x‖ ∂μ
  let J := fun k=>∫ x in D k,‖gundyDiff μ filt f k x‖ ∂μ
  have hI : 0≤I := integral_nonneg (fun _=>norm_nonneg _)
  have hD (k:ℕ) : MeasurableSet (D k) := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
  let U := ⋃ k:Fin N,D k.val
  have hd : Pairwise (Function.onFun Disjoint (fun k:Fin N=>D k.val)) :=
    fun i j h=>gundyCross_pairwiseDisjoint μ filt f a (fun H=>h (Fin.ext H))
  have hUb : U⊆(A N)ᶜ := iUnion_subset (fun k=>gundyCross_subset_bad μ filt f a k.isLt)
  have hdmeas : a*(∑ k ∈ Finset.range N,(μ (D k)).toReal)≤I := by
    rw [←Fin.sum_univ_eq_sum_range (fun k=>(μ (D k)).toReal) N,
      ←ENNReal.toReal_sum (fun k _=>measure_ne_top μ _),←tsum_fintype (L:=.unconditional (Fin N)),←measure_iUnion hd (fun k=>hD k.val)]
    exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hUb)) ha.le).trans
      (gundyBad_real_measure μ filt f hf ha N)
  have hJ := gundyCross_jump_budget μ filt f hf ha N
  change (∑ k ∈ Finset.range N,J k)≤2*I at hJ
  have hP (t:ℕ) : P t≤a*I := by
    have hpi := actual_sq_integrable_bdd μ _
      ((gundyBoundedValue_stronglyMeasurable μ filt f a t).mono (filt.le t)).aestronglyMeasurable
      (gundyBoundedValue_ae_bdd μ filt f hf ha.le t)
    have hv := gundyBoundedValue_ae_bdd μ filt f hf ha.le t
    have H := actual_hilbert_condExp_norm_le μ (filt.le t) f hf
    have H0 := condExp_nonneg (μ:=μ) (m:=filt t) (Eventually.of_forall (fun x=>norm_nonneg (f x)))
    have hpoint : ∀ᵐ x ∂μ,‖gundyBoundedValue μ filt f a t x‖^2≤a*μ[fun x=>‖f x‖|filt t] x := by
      filter_upwards [hv,H,H0] with x hx hy hz
      by_cases h : x∈A t
      · change x∈gundyGood μ filt f a t at h
        rw [gundyBoundedValue,indicator_of_mem h] at hx ⊢
        rw [pow_two]; exact mul_le_mul hx hy (norm_nonneg _) ha.le
      · change x∉gundyGood μ filt f a t at h
        rw [gundyBoundedValue,indicator_of_notMem h,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
        exact mul_nonneg ha.le hz
    have H' := integral_mono_ae hpi (integrable_condExp.const_mul a) hpoint
    rw [integral_const_mul,integral_condExp (filt.le t)] at H'
    exact H'
  have hP0 : 0≤P 0 := integral_nonneg (fun _=>sq_nonneg _)
  have htelAux (q:ℕ) : (∑ k ∈ Finset.range q,(P (k+1)-P k))=P q-P 0 := by
    induction q with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  have htel := htelAux N
  have hstep (k:ℕ) : (∫ x,‖gundyGoodInc μ filt f a k x‖^2 ∂μ)≤
      P (k+1)-P k + a^2*(μ (D k)).toReal + 2*a*J k :=
    (gundyComp_corrected_energy μ filt f hf ha.le k).trans (gundyClipped_energy_step μ filt f hf ha.le k)
  calc
    _ ≤ ∑ k ∈ Finset.range N,(P (k+1)-P k+a^2*(μ (D k)).toReal+2*a*J k) := Finset.sum_le_sum (fun k _=>hstep k)
    _ = P N-P 0 + a^2*(∑ k ∈ Finset.range N,(μ (D k)).toReal)+2*a*(∑ k ∈ Finset.range N,J k) := by
      simp_rw [Finset.sum_add_distrib]
      rw [htel,←Finset.mul_sum,←Finset.mul_sum]
    _ ≤ a*I+a*(a*(∑ k ∈ Finset.range N,(μ (D k)).toReal))+2*a*(∑ k ∈ Finset.range N,J k) := by
      rw [←mul_assoc a a,←pow_two]
      linarith [hP N]
    _ ≤ _ := by
      rw [show 6*a*(∫ x,‖f x‖ ∂μ)=a*I+a*I+2*a*(2*I) by dsimp [I]; ring]
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hdmeas ha.le) _) (mul_le_mul_of_nonneg_left hJ (by positivity))

end
end R256.Actual

end

/-! ## R256.ActualGundyPaths -/

@[expose] public section

/-! Genuine finite Gundy martingale path, terminal L² energy, and
pointwise identity on the actual no-crossing event. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H]

def gundyGoodPath (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (t:ℕ) (x:Ω) : H :=
  ∑ k∈Finset.range t,gundyGoodInc μ filt f a k x

def gundyCompPath (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (t:ℕ) (x:Ω) : H :=
  ∑ k∈Finset.range t,gundyComp μ filt f a k x

theorem gundyGoodPath_integrable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (t:ℕ) : Integrable (gundyGoodPath μ filt f a t) μ :=
  integrable_finsetSum _ (fun k _=>gundyGoodInc_integrable μ filt f a k)

theorem gundyGoodPath_stronglyMeasurable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (t:ℕ) : StronglyMeasurable[filt t] (gundyGoodPath μ filt f a t) := by
  have hh (k:ℕ) (hk:k∈Finset.range t) : StronglyMeasurable[filt t] (gundyGoodInc μ filt f a k) :=
    (gundyGoodInc_stronglyMeasurable μ filt f a k).mono (filt.mono (Finset.mem_range.mp hk))
  change StronglyMeasurable[filt t] (fun x=>∑ k∈Finset.range t,gundyGoodInc μ filt f a k x)
  letI : MeasurableSpace Ω := filt t
  exact Finset.stronglyMeasurable_fun_sum _ (fun k hk=>hh k hk)


theorem gundyGoodPath_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (t:ℕ) :
    ∀ᵐ x ∂μ,‖gundyGoodPath μ filt f a t x‖≤(t:ℝ)*(4*a) := by
  filter_upwards [ae_all_iff.mpr (fun k=>gundyGoodInc_ae_bdd μ filt f hf ha k)] with x hx
  unfold gundyGoodPath
  calc
    _ ≤ ∑ k∈Finset.range t,‖gundyGoodInc μ filt f a k x‖ := norm_sum_le _ _
    _ ≤ ∑ k∈Finset.range t,(4*a:ℝ) := Finset.sum_le_sum (fun k _=>hx k)
    _ = _ := by simp

theorem gundyGoodPath_energy_identity (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (N:ℕ) :
    (∫ x,‖gundyGoodPath μ filt f a N x‖^2 ∂μ)=∑ k∈Finset.range N,∫ x,‖gundyGoodInc μ filt f a k x‖^2 ∂μ := by
  let G := gundyGoodPath μ filt f a
  let d := gundyGoodInc μ filt f a
  induction N with
  | zero => simp [G,gundyGoodPath]
  | succ k ih =>
    have hGm := gundyGoodPath_stronglyMeasurable μ filt f a k
    have hGb := gundyGoodPath_ae_bdd μ filt f hf ha k
    have hdi := gundyGoodInc_integrable μ filt f a k
    have hdb := gundyGoodInc_ae_bdd μ filt f hf ha k
    have hGsq := actual_sq_integrable_bdd μ _
      (hGm.mono (filt.le k)).aestronglyMeasurable hGb
    have hdsq := actual_sq_integrable_bdd μ _ hdi.aestronglyMeasurable hdb
    have hinnerI := actual_inner_integrable_bdd μ (G k) (d k) (hGm.mono (filt.le k)).aestronglyMeasurable hdi hGb
    have hinner := actual_condExp_integral_inner_bdd μ (filt.le k) (G k) (d k) hGm hdi (by positivity : 0≤(k:ℝ)*(4*a)) hGb
    have hinner0 : (∫ x,⟪G k x,d k x⟫_ℝ ∂μ)=0 := by
      rw [←hinner,←integral_zero Ω (μ:=μ) (G:=ℝ)]
      apply integral_congr_ae
      filter_upwards [gundyGoodInc_condExp_zero μ filt f a k] with x hx
      change μ[d k|filt k] x=0 at hx
      rw [hx,inner_zero_right]
    have hsplit (x:Ω) : G (k+1) x=G k x+d k x := by simp [G,d,gundyGoodPath,Finset.sum_range_succ]
    change (∫ x,‖G (k+1) x‖^2 ∂μ)=∑ j∈Finset.range (k+1),∫ x,‖d j x‖^2 ∂μ
    simp_rw [hsplit,norm_add_sq_real]
    rw [integral_add (f:=fun x=>‖G k x‖^2+2*⟪G k x,d k x⟫_ℝ) (hGsq.add (hinnerI.const_mul 2)) hdsq,
      integral_add (f:=fun x=>‖G k x‖^2) hGsq (hinnerI.const_mul 2),integral_const_mul,hinner0,mul_zero,add_zero,
      Finset.sum_range_succ]
    exact congrArg (fun x=>x+_) ih

theorem gundyGoodPath_condExp_terminal (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) {N t:ℕ} (ht:t≤N) :
    μ[gundyGoodPath μ filt f a N|filt t]=ᵐ[μ] gundyGoodPath μ filt f a t := by
  let d := gundyGoodInc μ filt f a
  let G := gundyGoodPath μ filt f a
  have H (k:ℕ) : μ[d k|filt t]=ᵐ[μ] fun x=>if k<t then d k x else 0 := by
    by_cases hk : k<t
    · simp only [hk,if_true]
      exact (condExp_of_stronglyMeasurable (filt.le t)
        ((gundyGoodInc_stronglyMeasurable μ filt f a k).mono (filt.mono (Nat.succ_le_of_lt hk)))
        (gundyGoodInc_integrable μ filt f a k)).eventuallyEq
    · simp only [hk,if_false]
      have H' := (condExp_condExp_of_le (μ:=μ) (f:=d k) (filt.mono (le_of_not_gt hk)) (filt.le k)).symm
      exact H'.trans ((condExp_congr_ae (μ:=μ) (m:=filt t) (gundyGoodInc_condExp_zero μ filt f a k)).trans (by rw [condExp_zero]; rfl))
  have hsum := condExp_finsetSum (μ:=μ) (m:=filt t) (s:=Finset.range N) (f:=d)
     (fun k _=>gundyGoodInc_integrable μ filt f a k)
  filter_upwards [hsum,ae_all_iff.mpr H] with x hx hw
  change μ[G N|filt t] x=G t x
  have he : (∑ k∈Finset.range N,d k)=G N := by funext x; simp [G,gundyGoodPath,d,Finset.sum_apply]
  rw [he,Finset.sum_apply] at hx
  rw [hx]
  simp_rw [hw]
  change (∑ k∈Finset.range N,if k<t then d k x else 0)=∑ k∈Finset.range t,d k x
  rw [←Finset.sum_filter]
  congr 1
  ext k
  simp [Finset.mem_range]
  omega

theorem gundyPath_identity_good (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) {N:ℕ} (x:Ω) (hx : x∈gundyGood μ filt f a N) {t:ℕ} (ht:t≤N) :
    μ[f|filt t] x=gundyGoodPath μ filt f a t x+gundyCompPath μ filt f a t x+μ[f|filt 0] x := by
  have h (t:ℕ) (ht:t≤N) : μ[f|filt t] x=gundyGoodPath μ filt f a t x+gundyCompPath μ filt f a t x+μ[f|filt 0] x := by
    induction t with
    | zero => simp [gundyGoodPath,gundyCompPath]
    | succ t ih =>
      have hgood : x∈gundyGood μ filt f a (t+1) := gundyGood_antitone μ filt f a ht hx
      have H := ih (Nat.le_of_succ_le ht)
      rw [gundyGoodPath,gundyCompPath,Finset.sum_range_succ,Finset.sum_range_succ]
      have H2 : gundyGoodInc μ filt f a t x+gundyComp μ filt f a t x=
          μ[f|filt (t+1)] x-μ[f|filt t] x := by
        simp [gundyGoodInc,gundyClipped,hgood,gundyDiff]
      change μ[f|filt (t+1)] x=(gundyGoodPath μ filt f a t x+gundyGoodInc μ filt f a t x)+
        (gundyCompPath μ filt f a t x+gundyComp μ filt f a t x)+μ[f|filt 0] x
      rw [show (gundyGoodPath μ filt f a t x+gundyGoodInc μ filt f a t x)+
        (gundyCompPath μ filt f a t x+gundyComp μ filt f a t x)+μ[f|filt 0] x=
        (gundyGoodInc μ filt f a t x+gundyComp μ filt f a t x)+
        (gundyGoodPath μ filt f a t x+gundyCompPath μ filt f a t x+μ[f|filt 0] x) by abel,H2,←H]
      abel
  exact h t ht

theorem gundyPath_variation_good (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (N:ℕ) (x:Ω) (hx : x∈gundyGood μ filt f a N) :
    discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N≤
      discreteIntervalLux orliczPsi (fun t=>gundyGoodPath μ filt f a t x) 0 N+
      ENNReal.ofReal (∑ k∈Finset.range N,‖gundyComp μ filt f a k x‖) := by
  let G := fun t=>gundyGoodPath μ filt f a t x
  let B := fun t=>gundyCompPath μ filt f a t x
  have H := discreteIntervalLux_congr_on orliczPsi (fun t=>μ[f|filt t] x) (fun t=>G t+B t+μ[f|filt 0] x)
    (a:=0) (b:=N) (fun t ht=>gundyPath_identity_good μ filt f a x hx ht.2)
  rw [H,discreteIntervalLux_translate]
  apply (discreteIntervalLux_add_paths G B 0 N).trans
  apply add_le_add_right
  have H' := discreteIntervalLux_le_totalVariation B N
  apply H'.trans
  have he (k:ℕ) : B (k+1)-B k=gundyComp μ filt f a k x := by simp [B,gundyCompPath,Finset.sum_range_succ]
  simp_rw [he]
  exact le_rfl
end
end R256.Actual

end

/-! ## R256.ActualGundyWeak -/

@[expose] public section

/-! Genuine Gundy weak-(1,1) transfer from a strong unweighted critical
L² estimate. The corrected good process is a true Hilbert conditional
martingale; crossing and compensation costs are paid exactly once.
This removes the need to assume an unweighted weak theorem separately,
without claiming the critical L² theorem itself. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_gundy_weak_finite (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    {D : ℝ} (hD : 0≤D)
    (hL2 : ∀ g : Ω→H,Integrable g μ→Integrable (fun x=>‖g x‖^2) μ→
      (∫⁻ x,(variationLux orliczPsi (fun n=>μ[g|filt n] x))^(2:ℕ) ∂μ)≤
        ENNReal.ofReal (D*(∫ x,‖g x‖^2 ∂μ)))
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    μ {x|ENNReal.ofReal a<discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N}≤
      ENNReal.ofReal ((5+24*D)*(∫ x,‖f x‖ ∂μ)/a) := by
  let A := gundyGood μ filt f a N
  let G := gundyGoodPath μ filt f a
  let T := fun x=>∑ k∈Finset.range N,‖gundyComp μ filt f a k x‖
  let U := fun x=>discreteIntervalLux orliczPsi (fun t=>G t x) 0 N
  let I := ∫ x,‖f x‖ ∂μ
  let b := ENNReal.ofReal (a/2)
  have hb : 0<b := ENNReal.ofReal_pos.mpr (by positivity)
  have hbfin : b≠⊤ := ENNReal.ofReal_ne_top
  have hI : 0≤I := integral_nonneg (fun _=>norm_nonneg _)
  let E := {x|ENNReal.ofReal a<discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N}
  let E1 := {x|b<U x}
  let E2 := {x|a/2<T x}
  have hinc : E⊆Aᶜ∪E1∪E2 := by
    intro x hx
    by_cases hA : x∈A
    · by_cases h1 : x∈E1
      · exact Or.inl (Or.inr h1)
      · by_cases h2 : x∈E2
        · exact Or.inr h2
        · exfalso
          have H := gundyPath_variation_good μ filt f a N x hA
          change discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N≤U x+ENNReal.ofReal (T x) at H
          have h1' : U x≤b := le_of_not_gt h1
          have h2' : T x≤a/2 := le_of_not_gt h2
          have H' := H.trans (add_le_add h1' (ENNReal.ofReal_le_ofReal h2'))
          dsimp [b] at H'
          rw [←ENNReal.ofReal_add (by positivity : 0≤a/2) (by positivity : 0≤a/2),show a/2+a/2=a by ring] at H'
          exact (not_lt_of_ge H') hx
    · exact Or.inl (Or.inl hA)
  have hBad : μ Aᶜ≤ENNReal.ofReal (I/a) := gundyBad_weak μ filt f hf ha N
  have hGi : Integrable (G N) μ := gundyGoodPath_integrable μ filt f a N
  have hGsq : Integrable (fun x=>‖G N x‖^2) μ := actual_sq_integrable_bdd μ _
    hGi.aestronglyMeasurable (gundyGoodPath_ae_bdd μ filt f hf ha.le N)
  have hGenergy : (∫ x,‖G N x‖^2 ∂μ)≤6*a*I := by
    rw [gundyGoodPath_energy_identity μ filt f hf ha.le N]
    exact actual_gundy_good_energy μ filt f hf ha N
  have hce (k:ℕ) : ∀ᵐ x ∂μ,k≤N→μ[G N|filt k] x=G k x := by
    by_cases Hk : k≤N
    · exact (gundyGoodPath_condExp_terminal μ filt f a Hk).mono (fun _ h _=>h)
    · exact Eventually.of_forall (fun _ h=>False.elim (Hk h))
  have hU : ∀ᵐ x ∂μ,U x≤variationLux orliczPsi (fun k=>μ[G N|filt k] x) := by
    filter_upwards [ae_all_iff.mpr hce] with x hx
    have H := discreteIntervalLux_congr_on orliczPsi (fun t=>G t x) (fun t=>μ[G N|filt t] x)
      (a:=0) (b:=N) (fun t ht=>(hx t ht.2).symm)
    change discreteIntervalLux orliczPsi (fun t=>G t x) 0 N≤_
    rw [H]
    exact discreteIntervalLux_le_all _ _ _ _
  let V := fun x=>variationLux orliczPsi (fun k=>μ[G N|filt k] x)
  have hVm : Measurable V := by
    change Measurable (fun x=>variationLux orliczPsi (fun k=>μ[G N|filt k] x))
    rw [←psiAlpha_one_eq]
    exact measurable_variationLux_PsiAlpha (α:=1) (by norm_num) _ (fun k=>(stronglyMeasurable_condExp.mono (filt.le k)).measurable)
  have hE1 : μ E1≤ENNReal.ofReal (24*D*I/a) := by
    have he : μ E1≤μ {x|b^2≤V x^2} := by
      apply measure_mono_ae
      filter_upwards [hU] with x hx hE
      exact pow_le_pow_left' ((show b<U x from hE).le.trans hx) 2
    have hb2 : b^2≠0 := pow_ne_zero _ hb.ne'
    have hb2fin : b^2≠⊤ := ENNReal.pow_ne_top hbfin
    apply he.trans
    apply (meas_ge_le_lintegral_div (hVm.pow_const (2:ℕ)).aemeasurable hb2 hb2fin).trans
    have H := hL2 (G N) hGi hGsq
    have H' : (∫⁻ x,V x^2 ∂μ)≤ENNReal.ofReal (D*(6*a*I)) :=
      H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hGenergy hD))
    apply (ENNReal.div_le_div_right H' (b^2)).trans
    dsimp [b]
    rw [←ENNReal.ofReal_pow (by positivity : 0≤a/2),←ENNReal.ofReal_div_of_pos (by positivity : 0<(a/2)^2)]
    apply ENNReal.ofReal_le_ofReal
    have H0 : (D*(6*a*I))/((a/2)^2)=24*D*I/a := by field_simp [ha.ne'] <;> ring
    exact le_of_eq H0
  have hTm : Measurable T := by
    dsimp [T]
    exact Finset.measurable_sum _ (fun k _=>(stronglyMeasurable_condExp.mono (filt.le k)).measurable.norm)
  have hTi : Integrable T μ := integrable_finsetSum _ (fun k _=>integrable_condExp.norm)
  have hTn (x:Ω) : 0≤T x := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hTmass : (∫ x,T x ∂μ)≤2*I := by
    dsimp [T]
    rw [integral_finsetSum (f:=fun k x=>‖gundyComp μ filt f a k x‖) _ (fun k _=>integrable_condExp.norm)]
    exact gundyComp_L1_budget μ filt f hf ha N
  have hE2 : μ E2≤ENNReal.ofReal (4*I/a) := by
    have he : μ E2≤μ {x|b≤ENNReal.ofReal (T x)} :=
      measure_mono (fun x hx=>ENNReal.ofReal_le_ofReal (show a/2<T x from hx).le)
    apply he.trans
    apply (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp hTm).aemeasurable hb.ne' hbfin).trans
    change (∫⁻ x,ENNReal.ofReal (T x) ∂μ)/b≤_
    rw [←ofReal_integral_eq_lintegral_ofReal hTi (Eventually.of_forall hTn)]
    dsimp [b]
    rw [←ENNReal.ofReal_div_of_pos (by positivity : 0<a/2)]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_div_of_nonneg_right hTmass (by positivity)).trans_eq (by ring)
  change μ E≤_
  calc
    _ ≤ μ (Aᶜ∪E1∪E2) := measure_mono hinc
    _ ≤ μ (Aᶜ∪E1)+μ E2 := measure_union_le _ _
    _ ≤ (μ Aᶜ+μ E1)+μ E2 := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (ENNReal.ofReal (I/a)+ENNReal.ofReal (24*D*I/a))+ENNReal.ofReal (4*I/a) :=
      add_le_add (add_le_add hBad hE1) hE2
    _ = _ := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [I]; ring

theorem actual_gundy_weak_all (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    {D : ℝ} (hD : 0≤D)
    (hL2 : ∀ g : Ω→H,Integrable g μ→Integrable (fun x=>‖g x‖^2) μ→
      (∫⁻ x,(variationLux orliczPsi (fun n=>μ[g|filt n] x))^(2:ℕ) ∂μ)≤
        ENNReal.ofReal (D*(∫ x,‖g x‖^2 ∂μ)))
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) :
    μ {x|ENNReal.ofReal a<variationLux orliczPsi (fun t=>μ[f|filt t] x)}≤
      ENNReal.ofReal ((5+24*D)*(∫ x,‖f x‖ ∂μ)/a) := by
  let E := fun N:ℕ=>{x|ENNReal.ofReal a<discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N}
  have he : {x|ENNReal.ofReal a<variationLux orliczPsi (fun t=>μ[f|filt t] x)}=⋃ N,E N := by
    ext x
    rw [mem_iUnion]
    change ENNReal.ofReal a<variationLux orliczPsi (fun t=>μ[f|filt t] x)↔∃ N,ENNReal.ofReal a<
      discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N
    rw [actual_variationLux_eq_iSup_interval,lt_iSup_iff]
  have hmono : Monotone E := by
    intro n m hnm x hx
    exact hx.trans_le (discreteIntervalLux_mono _ _ (fun t ht=>⟨ht.1,ht.2.trans hnm⟩))
  rw [he,hmono.directed_le.measure_iUnion]
  exact iSup_le (fun N=>actual_gundy_weak_finite μ filt hD hL2 f hf ha N)

end
end R256.Actual

end

/-! ## R256.ActualStrong2Weighted -/

@[expose] public section

/-! All genuine discrete weighted consequences from the sole critical
strong L² estimate. No additional weak-(1,1) hypothesis. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_weightedCritical_generalWeights_from_strong2 (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) {D p Q : ℝ}
    (hD : 0≤D) (hp : 1<p) (hQ : 0≤Q)
    (hL2 : ∀ (ν : Measure Ω), IsFiniteMeasure ν→∀ g : Ω→H, Integrable g ν→
      Integrable (fun x=>‖g x‖^2) ν→
      (∫⁻ x,(variationLux orliczPsi (fun n=>ν[g|filt n] x))^(2:ℕ) ∂ν)≤
        ENNReal.ofReal (D*(∫ x,‖g x‖^2 ∂ν)))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (2*(4*(5+24*D+1))+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  apply actual_weightedCritical_generalWeights μ filt (C:=5+24*D) (K:=4*(5+24*D+1)) (by positivity) (by linarith) le_rfl hp hQ ?_ σ w hσ hw hσp hwp hdual hAp f hfm hfLp
  intro ν hν g hg v hv
  letI : IsFiniteMeasure ν := hν
  exact actual_gundy_weak_all ν filt hD (hL2 ν hν) g hg hv

theorem actual_weightedR_generalWeights_from_strong2 (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) {D p Q r : ℝ}
    (hr : 2<r) (hD : 0≤D) (hp : 1<p) (hQ : 0≤Q)
    (hL2 : ∀ (ν : Measure Ω), IsFiniteMeasure ν→∀ g : Ω→H, Integrable g ν→
      Integrable (fun x=>‖g x‖^2) ν→
      (∫⁻ x,(variationLux orliczPsi (fun n=>ν[g|filt n] x))^(2:ℕ) ∂ν)≤
        ENNReal.ofReal (D*(∫ x,‖g x‖^2 ∂ν)))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationR r (fun t=>actualLocalCondExp μ filt σ w f t x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (2*(4*(5+24*D+1))+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)) := by
  apply actual_weightedR_generalWeights μ filt hr (C:=5+24*D) (K:=4*(5+24*D+1)) (by positivity) (by linarith) le_rfl hp hQ ?_ σ w hσ hw hσp hwp hdual hAp f hfm hfLp
  intro ν hν g hg v hv
  letI : IsFiniteMeasure ν := hν
  exact actual_gundy_weak_all ν filt hD (hL2 ν hν) g hg hv

end
end R256.Actual

end

/-! ## R256.ActualCriticalMain -/

@[expose] public section

/-! Actual arbitrary-filtration unweighted critical strong L² and
unconditional weak and weighted consequences on all discrete horizons.
No stochastic estimate remains as a premise. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_critical_strong2_all (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:Integrable f μ)
    (hf2:Integrable (fun x=>‖f x‖^2) μ) :
    (∫⁻ x,(variationLux orliczPsi (fun k=>μ[f|filt k] x))^(2:ℕ) ∂μ)≤
      ENNReal.ofReal (binaryCriticalD*(∫ x,‖f x‖^2 ∂μ)) := by
  let M := fun k=>μ[f|filt k]
  let U := fun N x=>discreteIntervalLux orliczPsi (fun k=>M k x) 0 N
  have hfLp:MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf.1).mpr hf2
  have hM (k:ℕ) : Measurable (M k) := (stronglyMeasurable_condExp.mono (filt.le k)).measurable
  have hMLp (k:ℕ) (hk:k≤k) : MemLp (M k) 2 μ := hfLp.condExp one_le_two
  have hUm (N:ℕ) : Measurable (U N) := (discreteIntervalLux_measurable_at filt (fun n=>μ[f|filt n])
    (fun _=>stronglyMeasurable_condExp.measurable) (a:=0) (b:=N) (r:=N) le_rfl).mono (filt.le N) le_rfl
  have hmono : Monotone (fun N x=>(U N x)^2) := by
    intro n m hnm x
    exact pow_le_pow_left' (discreteIntervalLux_mono _ _ (fun k hk=>⟨hk.1,hk.2.trans hnm⟩)) 2
  have hI (N:ℕ) : (∫⁻ x,U N x^2 ∂μ)≤ENNReal.ofReal (binaryCriticalD*∫ x,‖f x‖^2 ∂μ) := by
    let W:=fun x=>finiteLuxReal (fun k=>M k x) N
    have hW := finiteLuxReal_memLp μ M N hM (fun k _=>hMLp k le_rfl)
    have hI2 := (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mp hW
    have he : (∫⁻ x,U N x^2 ∂μ)=ENNReal.ofReal (∫ x,W x^2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI2 (Eventually.of_forall (fun _=>sq_nonneg _))]
      apply lintegral_congr
      intro x
      change (U N x)^2=ENNReal.ofReal ((U N x).toReal^2)
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (finiteLux_ne_top _ N)]
    rw [he]
    exact ENNReal.ofReal_le_ofReal (actual_critical_strong2_finite_real μ filt f hfLp N)
  have hEq (x:Ω) : (variationLux orliczPsi (fun k=>M k x))^(2:ℕ)=⨆ N,(U N x)^2 := by
    rw [actual_variationLux_eq_iSup_interval]
    have H:=actual_ennreal_rpow_iSup_pos (fun N=>U N x) (by norm_num : 0<(2:ℝ))
    simpa only [ENNReal.rpow_two,U] using H
  change (∫⁻ x,(variationLux orliczPsi (fun k=>M k x))^(2:ℕ) ∂μ)≤_
  simp_rw [hEq]
  rw [lintegral_iSup (f:=fun N x=>U N x^2) (fun N=>(hUm N).pow_const (2:ℕ)) hmono]
  exact iSup_le hI

def actualCriticalWeakC : ℝ := 5+24*binaryCriticalD

theorem actual_critical_weak (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) {s:ℝ} (hs:0<s) :
    μ {x|ENNReal.ofReal s<variationLux orliczPsi (fun k=>μ[f|filt k] x)}≤
      ENNReal.ofReal (actualCriticalWeakC*(∫ x,‖f x‖ ∂μ)/s) :=
  actual_gundy_weak_all μ filt binaryCriticalD_nonneg
    (fun g hg hg2=>actual_critical_strong2_all μ filt g hg hg2) f hf hs

theorem actual_r_weak (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) {r s:ℝ} (hr:2<r) (hs:0<s) :
    μ {x|ENNReal.ofReal s<variationR r (fun k=>μ[f|filt k] x)}≤
      ENNReal.ofReal (actualCriticalWeakC*allGrowthC*growthA r*(∫ x,‖f x‖ ∂μ)/s) := by
  let c:=allGrowthC*growthA r
  have hC : 0<allGrowthC := by
    unfold allGrowthC
    exact mul_pos endpointGrowthC_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hc : 0<c := mul_pos hC (growthA_pos hr)
  have hsub : {x|ENNReal.ofReal s<variationR r (fun k=>μ[f|filt k] x)}⊆
      {x|ENNReal.ofReal (s/c)<variationLux orliczPsi (fun k=>μ[f|filt k] x)} := by
    intro x hx
    have H := actual_endpoint_controls_all_variation r hr (fun k=>μ[f|filt k] x)
    rw [psiAlpha_one_eq] at H
    change ENNReal.ofReal (s/c)<variationLux _ _
    by_contra! hn
    have H' := H.trans (mul_le_mul_right hn (ENNReal.ofReal c))
    change variationR r (fun k=>μ[f|filt k] x)≤ENNReal.ofReal c*ENNReal.ofReal (s/c) at H'
    rw [←ENNReal.ofReal_mul hc.le, show c*(s/c)=s by field_simp [hc.ne']] at H'
    exact (not_lt_of_ge H') hx
  apply (measure_mono hsub).trans
  have H := actual_critical_weak μ filt f hf (s:=s/c) (by positivity)
  convert H using 2
  dsimp [c]
  field_simp [hs.ne',hC.ne',(growthA_pos hr).ne'] <;> ring

def actualCriticalStrongFactor (p Q:ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*(4*(actualCriticalWeakC+1))+1)*actualSparseFactor p Q

theorem actual_weighted_critical_integrable (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p Q:ℝ} (hp:1<p) (hQ:0≤Q)
    (σ w:Ω→ℝ≥0) (hσ:Measurable σ) (hw:Measurable w)
    (hσp:∀ x,0<σ x) (hwp:∀ x,0<w x)
    (hdual:∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp:actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun k=>μ[f|filt k] x))^p
      ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤actualCriticalStrongFactor p Q*
      (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let g:=hf.1.mk f
  have hfg : f=ᵐ[μ] g := hf.1.ae_eq_mk
  have hg : Integrable g μ := (integrable_congr hfg).mp hf
  have hgmeas : Measurable g := hf.1.measurable_mk
  let η:=μ.withDensity (fun x=>(w x:ℝ≥0∞))
  have hfgη : f=ᵐ[η] g := (withDensity_absolutelyContinuous μ _).ae_le hfg
  have hI : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂η)=(∫⁻ x,ENNReal.ofReal (‖g x‖^p) ∂η) :=
    lintegral_congr_ae (hfgη.mono (fun x h=>by change ENNReal.ofReal (‖f x‖^p)=ENNReal.ofReal (‖g x‖^p); rw [h]))
  have H := actual_weightedCritical_generalWeights_from_strong2 μ filt binaryCriticalD_nonneg hp hQ
    (fun ν hν g hg hg2=>by letI:IsFiniteMeasure ν:=hν; exact actual_critical_strong2_all ν filt g hg hg2)
    σ w hσ hw hσp hwp hdual hAp g hgmeas (by rwa [←hI])
  have hcover := actualWeightGate_ae_cover μ filt σ w hσ hw hσp hwp hp hdual hAp
  have hce (k:ℕ) : actualLocalCondExp μ filt σ w g k=ᵐ[μ] μ[f|filt k] :=
    (actualLocalCondExp_agrees_global μ filt σ w g hg k hcover).trans (condExp_congr_ae hfg.symm)
  have hceη : ∀ᵐ x ∂η,∀ k,actualLocalCondExp μ filt σ w g k x=μ[f|filt k] x :=
    (withDensity_absolutelyContinuous μ _).ae_le (ae_all_iff.mpr hce)
  have hV : (∫⁻ x,(variationLux orliczPsi (fun k=>actualLocalCondExp μ filt σ w g k x))^p ∂η)=
      ∫⁻ x,(variationLux orliczPsi (fun k=>μ[f|filt k] x))^p ∂η := by
    apply lintegral_congr_ae
    filter_upwards [hceη] with x hx
    rw [funext hx]
  change (∫⁻ x,(variationLux orliczPsi (fun k=>actualLocalCondExp μ filt σ w g k x))^p ∂η)^(1/p)≤
     actualCriticalStrongFactor p Q*(∫⁻ x,ENNReal.ofReal (‖g x‖^p) ∂η)^(1/p) at H
  rwa [hV,←hI] at H

theorem actual_weighted_r_integrable (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p Q r:ℝ} (hr:2<r) (hp:1<p) (hQ:0≤Q)
    (σ w:Ω→ℝ≥0) (hσ:Measurable σ) (hw:Measurable w)
    (hσp:∀ x,0<σ x) (hwp:∀ x,0<w x)
    (hdual:∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp:actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationR r (fun k=>μ[f|filt k] x))^p
      ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤ENNReal.ofReal (allGrowthC*growthA r)*
        (actualCriticalStrongFactor p Q*(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)) := by
  let η:=μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let R:=fun x=>variationR r (fun k=>μ[f|filt k] x)
  let V:=fun x=>variationLux orliczPsi (fun k=>μ[f|filt k] x)
  let c:=ENNReal.ofReal (allGrowthC*growthA r)
  have hp0:0<p := by linarith
  have hpoint (x:Ω) : R x≤c*V x := by
    have H:=actual_endpoint_controls_all_variation r hr (fun k=>μ[f|filt k] x)
    simpa only [psiAlpha_one_eq] using H
  have hVm:Measurable V := by
    dsimp [V]
    rw [←psiAlpha_one_eq]
    exact measurable_variationLux_PsiAlpha (α:=1) (by norm_num) _ (fun k=>(stronglyMeasurable_condExp.mono (filt.le k)).measurable)
  have hI : (∫⁻ x,R x^p ∂η)≤c^p*(∫⁻ x,V x^p ∂η) := by
    rw [←lintegral_const_mul (f:=fun x=>V x^p) _ (hVm.pow_const p)]
    exact lintegral_mono (fun x=>by have H:=ENNReal.rpow_le_rpow (hpoint x) hp0.le; rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at H)
  have H := ENNReal.rpow_le_rpow hI (by positivity : 0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  exact H.trans (mul_le_mul_right (actual_weighted_critical_integrable μ filt hp hQ σ w hσ hw hσp hwp hdual hAp f hf hfLp) c)

end
end R256.Actual

end

/-! ## R256.ActualWeightRepresentative -/

@[expose] public section

/-! The original a.e. positive finite weight, not a stronger everywhere
positive or finite-integrable assumption. True A_p congruence and
original weighted measure are preserved by the representative. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} [m0:MeasurableSpace Ω]

theorem positiveCondExp_congr_ae (μ:Measure Ω) (m:MeasurableSpace Ω)
    (v w:Ω→ℝ≥0∞) (h:v=ᵐ[μ] w) :
    @positiveCondExp Ω m0 μ m v=ᵐ[μ] @positiveCondExp Ω m0 μ m w := by
  have hN (n:ℕ) : μ[truncWeight v n|m]=ᵐ[μ] μ[truncWeight w n|m] :=
    condExp_congr_ae (h.mono (fun x hx=>by simp [truncWeight,hx]))
  filter_upwards [ae_all_iff.mpr hN] with x hx
  unfold positiveCondExp
  simp_rw [hx]

theorem actualAp_congr_ae (p:ℝ) (μ:Measure Ω) (filt:Filtration ℕ m0)
    (v w:Ω→ℝ≥0∞) (h:v=ᵐ[μ] w) : actualAp p μ filt v=actualAp p μ filt w := by
  unfold actualAp
  congr 1
  funext k
  apply essSup_congr_ae
  have hdual : dualWeight p v=ᵐ[μ] dualWeight p w := h.mono (fun x hx=>by simp [dualWeight,hx])
  filter_upwards [positiveCondExp_congr_ae μ (filt k) v w h,
    positiveCondExp_congr_ae μ (filt k) _ _ hdual] with x hh hh'
  rw [hh,hh']

theorem actual_weight_representative (μ:Measure Ω) (w:Ω→ℝ≥0∞)
    (hw:AEMeasurable w μ) (hpos:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤) :
    ∃ v:Ω→ℝ≥0,Measurable v ∧ (∀ x,0<v x) ∧
      (fun x=>(v x:ℝ≥0∞))=ᵐ[μ] w := by
  let z:=hw.mk w
  have hz:Measurable z := hw.measurable_mk
  let A := {x|0<z x ∧ z x≠⊤}
  have htop : MeasurableSet {x|z x=⊤} := hz (measurableSet_singleton _)
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const hz).inter htop.compl
  let v:=fun x=>if x∈A then (z x).toNNReal else 1
  refine ⟨v,Measurable.ite hAm hz.ennreal_toNNReal measurable_const,?_,?_⟩
  · intro x
    by_cases h:x∈A
    · have hh := h.2
      change 0 < (if x∈A then (z x).toNNReal else (1:ℝ≥0))
      rw [if_pos h]
      have H : ((z x).toNNReal:ℝ≥0∞)=z x := ENNReal.coe_toNNReal hh
      exact ENNReal.coe_pos.mp (by rw [H]; exact h.1)
    · simp [v,h]
  · filter_upwards [hpos,hw.ae_eq_mk] with x hx he
    change w x=z x at he
    have hA:x∈A := by change 0<z x ∧ z x≠⊤; rwa [←he]
    change (↑(if x∈A then (z x).toNNReal else 1):ℝ≥0∞)=w x
    rw [if_pos hA,ENNReal.coe_toNNReal hA.2,←he]

theorem actualSparseFactor_power (p Q:ℝ) (hp:1<p) (hQ:0≤Q) :
    actualSparseFactor p Q=actualSparseFactor p 1*ENNReal.ofReal (Q^gammaP p) := by
  unfold actualSparseFactor actualSparseApScale gammaP
  split_ifs with hh
  · have ha : 1/(p-1)≤1 := (div_le_iff₀ (by linarith : 0<p-1)).mpr (by linarith)
    rw [max_eq_left ha,Real.rpow_one]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),mul_one]
    ac_rfl
  · have ha : 1≤1/(p-1) := (le_div_iff₀ (by linarith : 0<p-1)).mpr (by linarith)
    rw [max_eq_right ha,Real.one_rpow,mul_one,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    ac_rfl

theorem actualCriticalStrongFactor_power (p Q:ℝ) (hp:1<p) (hQ:0≤Q) :
    actualCriticalStrongFactor p Q=actualCriticalStrongFactor p 1*ENNReal.ofReal (Q^gammaP p) := by
  unfold actualCriticalStrongFactor
  rw [actualSparseFactor_power p Q hp hQ,mul_assoc]

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_weighted_critical_ae (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p Q:ℝ} (hp:1<p) (hQ:0≤Q)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≤ENNReal.ofReal Q) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun k=>μ[f|filt k] x))^p ∂μ.withDensity w)^(1/p)≤
      actualCriticalStrongFactor p 1*ENNReal.ofReal (Q^gammaP p)*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p) := by
  obtain ⟨v,hv,hvp,hvw⟩:=actual_weight_representative μ w hw hwp
  let σ:=fun x=> (v x)^(-(1/(p-1)))
  have hσ : Measurable σ := by
    have H : (fun x=>(σ x:ℝ)) = (fun x=>(v x:ℝ)^(-(1/(p-1)))) :=
      funext (fun x=>NNReal.coe_rpow _ _)
    exact (measurable_coe_nnreal_real_iff).mp (H ▸ hv.coe_nnreal_real.pow_const _)
  have hσp : ∀ x,0<σ x := fun x=>NNReal.rpow_pos (hvp x)
  have hd : ∀ x,(v x:ℝ)=(σ x:ℝ)^(1-p) := by
    intro x
    change (v x:ℝ)=((v x:ℝ)^(-(1/(p-1))))^(1-p)
    rw [←Real.rpow_mul (NNReal.coe_nonneg _),
      show -(1/(p-1))*(1-p)=1 by field_simp [show p-1≠0 by linarith] <;> ring]
    exact (Real.rpow_one _).symm
  have hA' := (le_of_eq (actualAp_congr_ae p μ filt _ w hvw)).trans hAp
  have hμ := withDensity_congr_ae hvw
  have h := actual_weighted_critical_integrable μ filt hp hQ σ v hσ hv hσp hvp hd hA' f hf (by rwa [hμ])
  rwa [hμ,actualCriticalStrongFactor_power p Q hp hQ] at h

theorem actual_weighted_r_ae (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p Q r:ℝ} (hr:2<r) (hp:1<p) (hQ:0≤Q)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≤ENNReal.ofReal Q) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    (∫⁻ x,(variationR r (fun k=>μ[f|filt k] x))^p ∂μ.withDensity w)^(1/p)≤
      ENNReal.ofReal (allGrowthC*growthA r)*(actualCriticalStrongFactor p 1*ENNReal.ofReal (Q^gammaP p)*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p)) := by
  obtain ⟨v,hv,hvp,hvw⟩:=actual_weight_representative μ w hw hwp
  let σ:=fun x=> (v x)^(-(1/(p-1)))
  have hσ : Measurable σ := by
    have H : (fun x=>(σ x:ℝ)) = (fun x=>(v x:ℝ)^(-(1/(p-1)))) :=
      funext (fun x=>NNReal.coe_rpow _ _)
    exact (measurable_coe_nnreal_real_iff).mp (H ▸ hv.coe_nnreal_real.pow_const _)
  have hσp : ∀ x,0<σ x := fun x=>NNReal.rpow_pos (hvp x)
  have hd : ∀ x,(v x:ℝ)=(σ x:ℝ)^(1-p) := by
    intro x
    change (v x:ℝ)=((v x:ℝ)^(-(1/(p-1))))^(1-p)
    rw [←Real.rpow_mul (NNReal.coe_nonneg _),
      show -(1/(p-1))*(1-p)=1 by field_simp [show p-1≠0 by linarith] <;> ring]
    exact (Real.rpow_one _).symm
  have hA' := (le_of_eq (actualAp_congr_ae p μ filt _ w hvw)).trans hAp
  have hμ := withDensity_congr_ae hvw
  have h := actual_weighted_r_integrable μ filt hr hp hQ σ v hσ hv hσp hvp hd hA' f hf (by rwa [hμ])
  rwa [hμ,actualCriticalStrongFactor_power p Q hp hQ] at h

end
end R256.Actual

end

/-! ## R256.ActualR256NormStatements -/

@[expose] public section

/-! Original weak norm normalization and matching strong/weak
Gaussian growth order, as actual Lp and weak-L1 statements. -/
namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators ProbabilityTheory
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_critical_weakNorm (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) :
    positiveWeakOne μ (fun x=>variationLux orliczPsi (fun k=>μ[f|filt k] x))≤
      ENNReal.ofReal (actualCriticalWeakC*(∫ x,‖f x‖ ∂μ)) := by
  unfold positiveWeakOne
  apply iSup_le
  intro t
  by_cases ht:0<t
  · rw [if_pos ht]
    apply (mul_le_mul_right (actual_critical_weak μ filt f hf ht) _).trans_eq
    rw [←ENNReal.ofReal_mul ht.le]
    congr 1
    field_simp [ht.ne']
  · rw [if_neg ht]
    exact bot_le

theorem actual_r_weakNorm (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) {r:ℝ} (hr:2<r) :
    positiveWeakOne μ (fun x=>variationR r (fun k=>μ[f|filt k] x))≤
      ENNReal.ofReal (actualCriticalWeakC*allGrowthC*growthA r*(∫ x,‖f x‖ ∂μ)) := by
  unfold positiveWeakOne
  apply iSup_le
  intro t
  by_cases ht:0<t
  · rw [if_pos ht]
    apply (mul_le_mul_right (actual_r_weak μ filt f hf hr ht) _).trans_eq
    rw [←ENNReal.ofReal_mul ht.le]
    congr 1
    field_simp [ht.ne']
  · rw [if_neg ht]
    exact bot_le

def gaussianGrowthLowerC (p:ℝ) : ℝ :=
  1/(64*(1+(eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 1)).toReal))

theorem gaussianGrowthLowerC_pos (p:ℝ) : 0<gaussianGrowthLowerC p := by
  unfold gaussianGrowthLowerC
  positivity

theorem actual_gaussian_growth_scaled_input (N:ℕ) (p:ℝ) (r:ℝ) (hr:2<r) :
    ENNReal.ofReal (gaussianGrowthLowerC p*growthA r)*
      eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1)≤
      ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/64) := by
  let P:=eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 1)
  let A:=Real.sqrt (N:ℝ)
  have hP:P≠⊤ := (memLp_id_gaussianReal' (μ:=0) (v:=1) _ ENNReal.ofReal_ne_top).eLpNorm_ne_top
  have hA:0≤A := Real.sqrt_nonneg _
  have hC:=gaussianGrowthLowerC_pos p
  have hG:=growthA_pos hr
  have he : gaussianGrowthLowerC p*P.toReal≤1/64 := by
    unfold gaussianGrowthLowerC
    change (1/(64*(1+P.toReal)))*P.toReal≤1/64
    have hden : 0<64*(1+P.toReal) := by positivity
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ hden).mpr
    linarith
  rw [gaussian_terminal_eLpNorm]
  change ENNReal.ofReal (gaussianGrowthLowerC p*growthA r)*(ENNReal.ofReal A*P)≤ENNReal.ofReal (A*growthA r/64)
  rw [←ENNReal.ofReal_toReal hP,←ENNReal.ofReal_mul hA,
    ←ENNReal.ofReal_mul (mul_nonneg hC.le hG.le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _=(gaussianGrowthLowerC p*P.toReal)*(A*growthA r) := by ring
    _≤(1/64)*(A*growthA r) := mul_le_mul_of_nonneg_right he (mul_nonneg hA hG.le)
    _=_ := by ring

theorem actual_gaussian_growth_norm_lower (r p:ℝ) (hr:2<r) (hp:1≤p)
    (hnear:Real.exp 16+201≤1/(r-2)) :
    let J:=Nat.floor (1/(r-2))
    let N:=2^J
    ENNReal.ofReal (gaussianGrowthLowerC p*growthA r)*
      eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1)≤
        positiveStrongNorm p (gMeasure N 1)
          (fun x=>variationR r (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) ∧
    ENNReal.ofReal (gaussianGrowthLowerC 1*growthA r)*
      eLpNorm (gPartial N N) 1 (gMeasure N 1)≤
        positiveWeakOne (gMeasure N 1)
          (fun x=>variationR r (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) := by
  dsimp only
  let N:ℕ:=2^(Nat.floor (1/(r-2)))
  let μ:=gMeasure N 1
  let A:=Real.sqrt (N:ℝ)*growthA r/16
  have hA:0<A := by dsimp [A,N]; exact div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (growthA_pos hr)) (by norm_num)
  have hprob := actual_gaussian_lower_growth r hr hnear
  let V:=fun x=>variationR r (actualConditionalPath μ (gFiltration N) (gPartial N N) x)
  have hprob' : (1/2:ℝ≥0∞)≤μ {x|ENNReal.ofReal A≤V x} := hprob
  have hS := strong_norm_half_event (measurable_actualVariationR μ (gFiltration N) r (gPartial N N)) p hp hprob'
  have hW := weak_norm_half_event hA hprob'
  constructor
  · apply (actual_gaussian_growth_scaled_input N p r hr).trans
    apply le_trans ?_ hS
    rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_one,←ENNReal.ofReal_div_of_pos (by norm_num),
      ←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [A]
    nlinarith [Real.sqrt_nonneg (N:ℝ),growthA_nonneg hr,mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (growthA_nonneg hr)]
  · have H:=actual_gaussian_growth_scaled_input N 1 r hr
    rw [ENNReal.ofReal_one] at H
    have he : ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/64)=ENNReal.ofReal (A/4) := by congr 1; dsimp [A]; ring
    rw [he] at H
    exact H.trans hW

end
end R256.Actual

end
