module
public import R564R566.DivergentInvariant
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators BoundedContinuousFunction InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def axisMeanOp (U:E →ₗᵢ[ℝ] E) (N:ℕ) : E →L[ℝ] E :=
  ((N+1:ℕ):ℝ)⁻¹ • ∑ i∈range (N+1),(U^i).toContinuousLinearMap

theorem axisMeanOp_norm (U:E →ₗᵢ[ℝ] E) (N:ℕ) : ‖axisMeanOp U N‖  ≤  1 := by
  unfold axisMeanOp
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have h : ∀ i:ℕ,‖(U^i).toContinuousLinearMap‖  ≤  1 := by
    intro i
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>h i)) (by positivity)).trans ?_
  simp [sum_const,nsmul_eq_mul]
  rw [inv_mul_cancel₀ (by positivity : (N:ℝ)+1≠0)]

theorem axisMeanOp_apply (U:E →ₗᵢ[ℝ] E) (N:ℕ) (g:E) :
    axisMeanOp U N g = ((N+1:ℕ):ℝ)⁻¹ • ∑ i∈range (N+1),(U^i) g := by
  simp [axisMeanOp]

theorem axisMeanOp_tendsto (U:E →ₗᵢ[ℝ] E) (g:E) :
    ∃ z:E,Tendsto (fun N=>axisMeanOp U N g) atTop (𝓝 z) := by
  let U' := U.toContinuousLinearMap
  have hnorm : ‖U'‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have h := U'.tendsto_birkhoffAverage_orthogonalProjection hnorm g
  have h' := h.comp (tendsto_add_atTop_nat 1)
  refine ⟨((U'.eqLocus (1:E →L[ℝ] E)).orthogonalProjectionOnto g : E),?_⟩
  apply Tendsto.congr' _ h'
  apply Eventually.of_forall
  intro N
  change birkhoffAverage ℝ U' id (N+1) g=axisMeanOp U N g
  symm
  rw [axisMeanOp_apply,birkhoffAverage,birkhoffSum]
  simp only [id_eq]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [LinearIsometry.coe_pow]
  rfl

theorem doubleMeanOp_tendsto (U V:E →ₗᵢ[ℝ] E) (g:E) :
    ∃ z:E,Tendsto (fun N=>axisMeanOp U N (axisMeanOp V N g)) atTop (𝓝 z) := by
  obtain ⟨v,hv⟩:=axisMeanOp_tendsto V g
  obtain ⟨z,hz⟩:=axisMeanOp_tendsto U v
  refine ⟨z,?_⟩
  have he : Tendsto (fun N=>axisMeanOp U N (axisMeanOp V N g-v)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun N=>by
      refine ((axisMeanOp U N).le_opNorm _).trans ?_
      simpa using mul_le_mul_of_nonneg_right (axisMeanOp_norm U N) (norm_nonneg _))
    simpa using (hv.sub (tendsto_const_nhds (x:=v))).norm
  convert he.add hz using 1
  · ext N
    simp
  · simp

variable {X:Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]

abbrev RealL2 (μ:Measure X) := Lp ℝ 2 μ

def bcfL2 (μ:ProbabilityMeasure X) (f:X →ᵇ ℝ) : RealL2 (μ:Measure X) :=
  (MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)).toLp f

theorem bcfL2_coe (μ:ProbabilityMeasure X) (f:X →ᵇ ℝ) :
    bcfL2 μ f =ᵐ[(μ:Measure X)] f := MemLp.coeFn_toLp _

theorem realL2_norm_sq {μ:Measure X} (g:RealL2 μ) :
    ‖g‖^2=∫ x,‖g x‖^2 ∂μ := by
  rw [Lp.norm_def]
  have h:=lpNorm_eq_integral_norm_rpow_toReal (p:=(2:ℝ≥0∞)) (by norm_num) (by simp)
    (Lp.aestronglyMeasurable g)
  rw [←toReal_eLpNorm] at h
  rw [h]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat]
  have hpos : 0 ≤ ∫ x,‖g x‖^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  rw [←one_div,←Real.sqrt_eq_rpow,Real.sq_sqrt hpos]

variable (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h))
variable (ν:ProbabilityMeasure X) (hInv:∀ h,MeasurePreserving (T h) (ν:Measure X) ν)

def pullIso (h:ℤ×ℤ) : RealL2 (ν:Measure X) →ₗᵢ[ℝ] RealL2 (ν:Measure X) :=
  Lp.compMeasurePreservingₗᵢ ℝ (T h) (hInv h)

theorem shift_iterate (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x)) (h:ℤ×ℤ) (i:ℕ) :
    (T h)^[i]=T (i • h) := by
  induction i with
  | zero => funext x; simp [hzero]
  | succ i ih =>
    rw [Function.iterate_succ',ih,succ_nsmul]
    funext x
    rw [add_comm (i • h) h]; exact (hadd h (i • h) x).symm

theorem pullIso_pow_coe (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (h:ℤ×ℤ) (i:ℕ) (g:RealL2 (ν:Measure X)) :
    (pullIso T ν hInv h ^ i) g =ᵐ[(ν:Measure X)] fun x=>g (T (i • h) x) := by
  rw [LinearIsometry.coe_pow]
  change (Lp.compMeasurePreserving (T h) (hInv h))^[i] g =ᵐ[(ν:Measure X)] _
  rw [Lp.compMeasurePreserving_iterate]
  refine (Lp.coeFn_compMeasurePreserving g ((hInv h).iterate i)).trans ?_
  apply ae_of_all
  intro x
  change g ((T h)^[i] x)=g (T (i • h) x)
  rw [shift_iterate T hzero hadd h i]

theorem axisMeanOp_pull_coe (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (h:ℤ×ℤ) (N:ℕ) (g:RealL2 (ν:Measure X)) :
    axisMeanOp (pullIso T ν hInv h) N g =ᵐ[(ν:Measure X)]
      (fun x=>((N+1:ℕ):ℝ)⁻¹*∑ i∈range (N+1),g (T (i • h) x)) := by
  rw [axisMeanOp_apply]
  filter_upwards [Lp.coeFn_smul (((N+1:ℕ):ℝ)⁻¹) (∑ i∈range (N+1),(pullIso T ν hInv h ^ i) g),
    Lp.coeFn_finsetSum (f:=fun i=>(pullIso T ν hInv h ^ i) g) (range (N+1)),
    ae_all_iff.mpr (fun i:ℕ=>pullIso_pow_coe T ν hInv hzero hadd h i g)] with x hx hs ht
  rw [hx]
  simp only [Pi.smul_apply,smul_eq_mul,hs,Finset.sum_apply,ht]

def rectMeanL2 (f:X →ᵇ ℝ) (N:ℕ) : RealL2 (ν:Measure X) :=
  axisMeanOp (pullIso T ν hInv (1,0)) N (axisMeanOp (pullIso T ν hInv (0,1)) N (bcfL2 ν f))

theorem rectMeanL2_coe (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (f:X →ᵇ ℝ) (N:ℕ) :
    rectMeanL2 T ν hInv f N =ᵐ[(ν:Measure X)] rectAverage T f N := by
  let v := axisMeanOp (pullIso T ν hInv (0,1)) N (bcfL2 ν f)
  have he : ∀ᵐ x ∂(ν:Measure X),v x =
    ((N+1:ℕ):ℝ)⁻¹*∑ j∈range (N+1),f (T (j • ((0,1):ℤ×ℤ)) x) := by
    have hbcf : ∀ᵐ x ∂(ν:Measure X),∀ j:ℕ,bcfL2 ν f (T (j • ((0,1):ℤ×ℤ)) x)=f (T (j • ((0,1):ℤ×ℤ)) x) :=
      ae_all_iff.mpr (fun j=>(hInv _).quasiMeasurePreserving.ae (bcfL2_coe ν f))
    filter_upwards [axisMeanOp_pull_coe T ν hInv hzero hadd (0,1) N (bcfL2 ν f),hbcf] with x hx h
    change v x=_
    rw [hx]
    simp_rw [h]
  have hall : ∀ᵐ x ∂(ν:Measure X),∀ i:ℕ,v (T (i • ((1,0):ℤ×ℤ)) x) =
    ((N+1:ℕ):ℝ)⁻¹*∑ j∈range (N+1),f (T (j • ((0,1):ℤ×ℤ)) (T (i • ((1,0):ℤ×ℤ)) x)) :=
    ae_all_iff.mpr (fun i=>(hInv _).quasiMeasurePreserving.ae he)
  filter_upwards [axisMeanOp_pull_coe T ν hInv hzero hadd (1,0) N v,hall] with x hx h
  change (axisMeanOp (pullIso T ν hInv (1,0)) N v) x=_
  rw [hx]
  simp_rw [h,←hadd]
  simp [rectAverage,←mul_sum,pow_two,mul_assoc]

include hInv in
theorem rectAverage_square_integral_tendsto (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (f:X →ᵇ ℝ) : ∃ L:ℝ,Tendsto (fun N=>∫ x,(rectAverage T f N x)^2 ∂(ν:Measure X)) atTop (𝓝 L) := by
  obtain ⟨z,hz⟩:=doubleMeanOp_tendsto (pullIso T ν hInv (1,0)) (pullIso T ν hInv (0,1)) (bcfL2 ν f)
  refine ⟨‖z‖^2,?_⟩
  have h := hz.norm.pow 2
  apply Tendsto.congr' _ h
  apply Eventually.of_forall
  intro N
  change ‖rectMeanL2 T ν hInv f N‖^2=_
  rw [realL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [rectMeanL2_coe T ν hInv hzero hadd f N] with x hx
  rw [hx,Real.norm_eq_abs,sq_abs]

end PTZ.R564R566
