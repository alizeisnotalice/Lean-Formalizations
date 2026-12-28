module
public import R564R566.DivergentEmpirical
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566
variable {X:Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]

/-- Countably many genuine BCF probes separate all probabilities on a compact metric space. -/
theorem countable_probability_probes :
    ∃ S:Set (X  →ᵇ  ℝ),S.Countable ∧ ∀ μ ν:ProbabilityMeasure X,
      (∀ f∈S,probe f μ=probe f ν) → μ=ν := by
  let U := fun f:X  →ᵇ  ℝ=>{p:ProbabilityMeasure X×ProbabilityMeasure X | probe f p.1≠probe f p.2}
  have hopen : ∀ f,IsOpen (U f) := fun f=>
    (isClosed_eq ((probe_continuous f).comp continuous_fst) ((probe_continuous f).comp continuous_snd)).isOpen_compl
  let D := {p:ProbabilityMeasure X×ProbabilityMeasure X | p.1≠p.2}
  have hcover : D ⊆ ⋃ f,U f := by
    intro p hp
    obtain ⟨f,hf⟩:=probe_separates hp
    exact mem_iUnion.mpr ⟨f,hf⟩
  obtain ⟨S,hSc,hS⟩:=(HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover U hopen hcover
  refine ⟨S,hSc,?_⟩
  intro μ ν h
  by_contra hn
  obtain ⟨f,hf⟩:=mem_iUnion.mp (hS (show (μ,ν)∈D from hn))
  obtain ⟨hmem,hne⟩:=mem_iUnion.mp hf
  exact hne (h f hmem)

def shiftProbe (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h)) (h:ℤ×ℤ) (f:X  →ᵇ  ℝ) : X  →ᵇ  ℝ :=
  f.compContinuous ⟨T h,hT h⟩
theorem shiftProbe_apply (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h)) (h:ℤ×ℤ) (f:X  →ᵇ  ℝ) (x:X) :
    shiftProbe T hT h f x=f (T h x) := rfl

theorem shifted_probe_map (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h)) (h:ℤ×ℤ) (f:X  →ᵇ  ℝ)
    (μ:ProbabilityMeasure X) :
    probe f (μ.map (T h))=probe (shiftProbe T hT h f) μ := by
  change (∫ y,f y ∂(μ.map (T h):Measure X))=_
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map (hT h).measurable.aemeasurable f.continuous.aestronglyMeasurable

theorem sum_shift_telescope (n:ℕ) (g:ℕ → ℝ) :
    (∑ i∈range (n+1),g (i+1)) - ∑ i∈range (n+1),g i = g (n+1)-g 0 := by
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  -- use the equivalent telescope by induction instead if sums have different shapes
  ring

/-- Translation by either unit direction has only boundary error in a true
rectangular average. -/
theorem rectShiftX_error (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h))
    (hadd:∀ h k x,T (h+k) x=T h (T k x)) (f:X  →ᵇ  ℝ) (N:ℕ) (x:X) :
    |rectAverage T (shiftProbe T hT (1,0) f) N x-rectAverage T f N x|   ≤  
      2*‖f‖/((N+1:ℕ):ℝ) := by
  unfold rectAverage
  rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have ht : ∀ i j:ℕ,shiftProbe T hT (1,0) f (T (i,j) x)=f (T (i+1,j) x) := by
    intro i j
    rw [shiftProbe_apply,←hadd]
    congr 2 <;> simp [add_comm]
  simp_rw [ht]
  rw [Finset.sum_comm (s:=range (N+1)) (t:=range (N+1)) (f:=fun i j=>f (T (i+1,j) x)),
    Finset.sum_comm (s:=range (N+1)) (t:=range (N+1)) (f:=fun i j=>f (T (i,j) x)),←sum_sub_distrib]
  have hTel : ∀ j:ℕ,(∑ i∈range (N+1),f (T ((i:ℤ)+1,j) x))-
      (∑ i∈range (N+1),f (T (i,j) x))=f (T (N+1,j) x)-f (T (0,j) x) := by
    intro j
    simpa using sum_shift_telescope N (fun i=>f (T (i,j) x))
  simp_rw [hTel]
  have hs : |∑ j∈range (N+1),(f (T (N+1,j) x)-f (T (0,j) x))|   ≤  
      ((N+1:ℕ):ℝ)*(2*‖f‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have H : (∑ _j∈range (N+1),(2*‖f‖))=((N+1:ℕ):ℝ)*(2*‖f‖) := by simp [nsmul_eq_mul]
    rw [←H]
    apply sum_le_sum
    intro j hj
    exact (abs_sub _ _).trans (by
      have ha := f.norm_coe_le_norm (T (N+1,j) x)
      have hb := f.norm_coe_le_norm (T (0,j) x)
      simpa [Real.norm_eq_abs,two_mul] using add_le_add ha hb)
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  have hp:0<((N+1:ℕ):ℝ) := by positivity
  field_simp <;> norm_num

theorem rectShiftY_error (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h))
    (hadd:∀ h k x,T (h+k) x=T h (T k x)) (f:X  →ᵇ  ℝ) (N:ℕ) (x:X) :
    |rectAverage T (shiftProbe T hT (0,1) f) N x-rectAverage T f N x|   ≤  
      2*‖f‖/((N+1:ℕ):ℝ) := by
  unfold rectAverage
  rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),←sum_sub_distrib]
  have ht : ∀ i j:ℕ,shiftProbe T hT (0,1) f (T (i,j) x)=f (T (i,j+1) x) := by
    intro i j
    rw [shiftProbe_apply,←hadd]
    congr 2 <;> simp [add_comm]
  simp_rw [ht]
  have hTel : ∀ i:ℕ,(∑ j∈range (N+1),f (T (i,(j:ℤ)+1) x))-
      (∑ j∈range (N+1),f (T (i,j) x))=f (T (i,N+1) x)-f (T (i,0) x) := by
    intro i
    simpa using sum_shift_telescope N (fun j=>f (T (i,j) x))
  simp_rw [hTel]
  have hs : |∑ i∈range (N+1),(f (T (i,N+1) x)-f (T (i,0) x))|   ≤  
      ((N+1:ℕ):ℝ)*(2*‖f‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have H : (∑ _j∈range (N+1),(2*‖f‖))=((N+1:ℕ):ℝ)*(2*‖f‖) := by simp [nsmul_eq_mul]
    rw [←H]
    apply sum_le_sum
    intro i hi
    exact (abs_sub _ _).trans (by
      have ha := f.norm_coe_le_norm (T (i,N+1) x)
      have hb := f.norm_coe_le_norm (T (i,0) x)
      simpa [Real.norm_eq_abs,two_mul] using add_le_add ha hb)
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  have hp:0<((N+1:ℕ):ℝ) := by positivity
  field_simp <;> norm_num

end PTZ.R564R566

namespace PTZ.R564R566
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
variable {X:Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]

def shiftDefect (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h)) (h:ℤ×ℤ) (f:X →ᵇ ℝ) :
    ProbabilityMeasure X →ᵇ ℝ :=
  ContinuousMap.equivBoundedOfCompact _ ℝ
    ⟨fun μ=>|probe (shiftProbe T hT h f) μ-probe f μ|,
      ((probe_continuous _).sub (probe_continuous f)).abs⟩

theorem shiftDefect_apply (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h)) (h:ℤ×ℤ) (f:X →ᵇ ℝ)
    (μ:ProbabilityMeasure X) :
    shiftDefect T hT h f μ=|probe (shiftProbe T hT h f) μ-probe f μ| := rfl

theorem limit_generator_probe_invariant (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h))
    (hadd:∀ h k x,T (h+k) x=T h (T k x)) (ν:ProbabilityMeasure X)
    (Λ:ProbabilityMeasure (ProbabilityMeasure X)) (ψ:ℕ → ℕ) (hψ:StrictMono ψ)
    (hlim:Tendsto (fun n=>rectangleLaw T hT ν (ψ n)) atTop (𝓝 Λ))
    (h:ℤ×ℤ) (hh:h=(1,0)∨h=(0,1)) (f:X →ᵇ ℝ) :
    ∀ᵐ μ ∂(Λ:Measure _),probe f (μ.map (T h))=probe f μ := by
  let F := shiftDefect T hT h f
  have he : ∀ N x,F (rectangleProbability T N x) ≤ 2*‖f‖/((N+1:ℕ):ℝ) := by
    intro N x
    rw [show F (rectangleProbability T N x)=_ from shiftDefect_apply T hT h f _,
      rectangle_integral,rectangle_integral]
    rcases hh with rfl|rfl
    · exact rectShiftX_error T hT hadd f N x
    · exact rectShiftY_error T hT hadd f N x
  have hNN : ∀ μ,F μ ≥ 0 := fun μ=>abs_nonneg _
  have hlimF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim F
  change Tendsto (fun n=>probe F (rectangleLaw T hT ν (ψ n))) atTop (𝓝 (probe F Λ)) at hlimF
  have hb : ∀ n,probe F (rectangleLaw T hT ν (ψ n)) ≤ 2*‖f‖/((ψ n+1:ℕ):ℝ) := by
    intro n
    rw [rectangleLaw_integral T hT ν]
    have hmeas : Integrable (fun x=>F (rectangleProbability T (ψ n) x)) (ν:Measure X) :=
      (integrable_const ‖F‖).mono' (F.continuous.comp (rectangleProbability_continuous T hT _)).aestronglyMeasurable
         (ae_of_all _ (fun x=> F.norm_coe_le_norm _))
    have hi := integral_mono hmeas (integrable_const _) (he (ψ n))
    simpa using hi
  have hpos : Tendsto (fun n=>2*‖f‖/((ψ n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have H : Tendsto (fun n=>((ψ n+1:ℕ):ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop))
    simp_rw [div_eq_mul_inv]
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp H)
  have hz : probe F Λ=0 := le_antisymm
    (le_of_tendsto_of_tendsto' hlimF hpos hb) (integral_nonneg hNN)
  have hzero := (integral_eq_zero_iff_of_nonneg hNN (F.integrable (Λ:Measure _))).mp (show (∫ x,F x ∂(Λ:Measure _))=0 from hz)
  filter_upwards [hzero] with μ hμ
  rw [shifted_probe_map T hT h f μ]
  have hEq : probe (shiftProbe T hT h f) μ-probe f μ=0 := abs_eq_zero.mp hμ
  exact sub_eq_zero.mp hEq

def invShifts (T:ℤ×ℤ → X → X) (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (hT:∀ h,Measurable (T h)) (μ:Measure X) : AddSubgroup (ℤ×ℤ) where
  carrier := {h | MeasurePreserving (T h) μ μ}
  zero_mem' := by
    refine ⟨hT 0,?_⟩
    rw [show T 0=id by funext x; exact hzero x,Measure.map_id]
  add_mem' := by
    intro a b ha hb
    have hc := ha.comp hb
    exact show MeasurePreserving (T (a+b)) μ μ from
      (show T (a+b)=T a∘T b by funext x; exact hadd a b x).symm ▸ hc
  neg_mem' := by
    intro a ha
    refine ⟨hT (-a),?_⟩
    calc
      _ = (μ.map (T a)).map (T (-a)) := by rw [ha.map_eq]
      _ = μ.map (T (-a)∘T a) := Measure.map_map (hT (-a)) (hT a)
      _ = μ := by
        rw [show T (-a)∘T a=id by funext x; simp [←hadd,neg_add_cancel,hzero],Measure.map_id]

theorem invariant_of_unit_generators (T:ℤ×ℤ → X → X) (hzero:∀ x,T 0 x=x)
    (hadd:∀ h k x,T (h+k) x=T h (T k x)) (hT:∀ h,Measurable (T h))
    (μ:Measure X) (h1:MeasurePreserving (T (1,0)) μ μ) (h2:MeasurePreserving (T (0,1)) μ μ) :
    ∀ h,MeasurePreserving (T h) μ μ := by
  let S := invShifts T hzero hadd hT μ
  intro h
  have hm1 : h.1 • (1,0)∈S := S.zsmul_mem h1 h.1
  have hm2 : h.2 • (0,1)∈S := S.zsmul_mem h2 h.2
  have he : h.1 • (1,0)+h.2 • (0,1)=h := by ext <;> simp
  have hh := S.add_mem hm1 hm2
  rw [he] at hh
  exact hh

theorem empirical_limit_invariant_ae (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h))
    (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x)) (ν:ProbabilityMeasure X)
    (Λ:ProbabilityMeasure (ProbabilityMeasure X)) (ψ:ℕ → ℕ) (hψ:StrictMono ψ)
    (hlim:Tendsto (fun n=>rectangleLaw T hT ν (ψ n)) atTop (𝓝 Λ)) :
    ∀ᵐ (μ:ProbabilityMeasure X) ∂(Λ:Measure _),∀ h:ℤ×ℤ,MeasurePreserving (T h) (μ:Measure X) (μ:Measure X) := by
  obtain ⟨S,hSc,hSep⟩:=countable_probability_probes (X:=X)
  letI : Countable S := hSc.to_subtype
  have hA : ∀ᵐ μ ∂(Λ:Measure _),∀ f:S,probe f.val (μ.map (T (1,0)))=probe f.val μ :=
    ae_all_iff.mpr (fun f=>limit_generator_probe_invariant T hT hadd ν Λ ψ hψ hlim _ (Or.inl rfl) f.val)
  have hB : ∀ᵐ μ ∂(Λ:Measure _),∀ f:S,probe f.val (μ.map (T (0,1)))=probe f.val μ :=
    ae_all_iff.mpr (fun f=>limit_generator_probe_invariant T hT hadd ν Λ ψ hψ hlim _ (Or.inr rfl) f.val)
  filter_upwards [hA,hB] with μ hu hv
  have h1 := hSep (μ.map (T (1,0))) μ (fun f hf=>hu ⟨f,hf⟩)
  have h2 := hSep (μ.map (T (0,1))) μ (fun f hf=>hv ⟨f,hf⟩)
  refine invariant_of_unit_generators T hzero hadd (fun h=>(hT h).measurable) (μ:Measure X) ?_ ?_
  · exact ⟨(hT _).measurable,congrArg ProbabilityMeasure.toMeasure h1⟩
  · exact ⟨(hT _).measurable,congrArg ProbabilityMeasure.toMeasure h2⟩

end PTZ.R564R566
