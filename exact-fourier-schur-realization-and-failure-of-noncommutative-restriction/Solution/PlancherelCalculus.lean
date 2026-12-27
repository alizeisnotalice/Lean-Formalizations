module

public import Solution.CompactGraph

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology Matrix.Norms.Elementwise ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
namespace PalomarR407
attribute [local instance] slMeasurable
variable {d : ℕ}

namespace PlancherelBridge

open R407 Set
open scoped InnerProductSpace ComplexOrder

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 260000

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩

variable {Γ : Subgroup (SL d)} {D : Set (V d)} {k : ℕ}
variable [DiscreteTopology Γ] [Countable Γ]

local instance haarSigma : SigmaFinite (haar Γ) := by
  unfold haar
  rw [dx_eq]
  exact (inferInstance : SigmaFinite ((volume : Measure (R407.RealMat d)).prod (Measure.count : Measure Γ)))

/-- Hilbert–Schmidt energy, with the column label summed outside the row label. -/
def hsEnergy (B : D → FiberOp Γ k) : ℝ≥0∞ :=
  ∫⁻ x, ∑' b : Γ × Fin k, ∑' a : Γ × Fin k, ‖entry (B x) a b‖ₑ ^ 2 ∂onSet D

/-- The j-th column on the physical product space. -/
def physicalColumn (f : Kernels (G Γ) k) (j : Fin k) (z : G Γ × Fin k) : ℂ :=
  f z.2 j z.1

/-- The j-th column on the Fourier side. The index r is the inverse of the
group component of the input label, since t r = t s⁻¹. -/
def spectralColumn (B : D → FiberOp Γ k) (j : Fin k)
    (z : (D × Γ × Γ) × Fin k) : ℂ :=
  entry (B z.1.1) (z.1.2.1,z.2) (z.1.2.2⁻¹,j)

/-- The L² change of coordinates applied separately to each input matrix column. -/
def ColumnTransform (U : OrbitUnitary Γ D k) (f : Kernels (G Γ) k)
    (B : D → FiberOp Γ k) : Prop :=
  ∀ j : Fin k, ∃ u : Hilbert (haar Γ) k,
    (u : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] physicalColumn f j ∧
    (U u : (D × Γ × Γ) × Fin k → ℂ) =ᵐ[ampMeasure (orbitMeasure Γ D) k] spectralColumn B j

/-- The coordinate vector in the definition has precisely its intended entries. -/
lemma unitVec_apply (i a : Γ × Fin k) : unitVec i a = if a = i then 1 else 0 := by
  let u : Γ × Fin k → ℂ := fun z => if z = i then 1 else 0
  have hu : MemLp u 2 (ampMeasure (Measure.count : Measure Γ) k) := by
    unfold ampMeasure
    rw [CoordinateBridge.counts]
    have he : u = ({i} : Set (Γ × Fin k)).indicator (fun _ => (1 : ℂ)) := by
      funext z
      simp [u,Set.indicator]
    rw [he]
    exact memLp_indicator_const 2 (measurableSet_singleton i).nullMeasurableSet 1
      (.inr (by simp))
  change (if h : MemLp u 2 (ampMeasure (Measure.count : Measure Γ) k)
    then h.toLp u else 0) a = u a
  rw [dif_pos hu]
  exact TraceBridge.amp_count_ae (P := fun t => hu.toLp u t = u t) hu.coeFn_toLp a

/-- Pairing with a coordinate vector recovers the indicated scalar entry. -/
lemma unitVec_inner (i : Γ × Fin k) (v : Hilbert (Measure.count : Measure Γ) k) :
    ⟪unitVec i,v⟫_ℂ = v i := by
  rw [L2.inner_def]
  have he : (fun a => ⟪unitVec i a,v a⟫_ℂ) = ({i} : Set (Γ × Fin k)).indicator v := by
    funext a
    by_cases ha : a = i <;> simp [unitVec_apply,ha,Set.indicator,RCLike.inner_apply]
  rw [he,integral_indicator (measurableSet_singleton i),integral_singleton]
  simp [ampMeasure,CoordinateBridge.counts,measureReal_def]

/-- Squaring a column in the counting Hilbert space gives its exact trace contribution. -/
lemma diag_square (B : FiberOp Γ k) (b : Γ × Fin k) :
    ENNReal.ofReal (entry (star B * B) b b).re =
      ∑' a : Γ × Fin k, ‖entry B a b‖ₑ ^ 2 := by
  have he : (entry (star B * B) b b).re = ‖B (unitVec b)‖ ^ 2 := by
    rw [entry,← unitVec_inner b ((star B * B) (unitVec b))]
    change (⟪unitVec b,ContinuousLinearMap.adjoint B (B (unitVec b))⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    change ((↑‖B (unitVec b)‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [he,actualLp2_energy]
  have hμ : ampMeasure (Measure.count : Measure Γ) k = Measure.count :=
    CoordinateBridge.counts
  have hr (g : Γ × Fin k → ℝ≥0∞) :
      (∫⁻ a, g a ∂ampMeasure (Measure.count : Measure Γ) k) = ∑' a, g a := by
    rw [hμ,lintegral_count]
  exact hr (fun a => ‖entry B a b‖ₑ ^ 2)

/-- The fiber trace of a positive square is the squared Hilbert–Schmidt norm,
including the possibility of a divergent sum. -/
lemma trace_square (B : FiberOp Γ k) :
    traceFiber (star B * B) = ∑' b : Γ × Fin k, ∑' a : Γ × Fin k, ‖entry B a b‖ₑ ^ 2 :=
  tsum_congr (diag_square B)

/-- No integration over a redundant multiplicity index occurs in the positive trace. -/
lemma trace_integral_square (B : D → FiberOp Γ k) :
    (∫⁻ x, traceFiber (star (B x) * B x) ∂onSet D) = hsEnergy B :=
  lintegral_congr fun x => trace_square (B x)

/-- Positive fields recover their full extended trace from the square roots on a conull set. -/
lemma trace_integral_root (F : D → FiberOp Γ k)
    (hF : ∀ᵐ x ∂onSet D, (F x).IsPositive) :
    (∫⁻ x, traceFiber (F x) ∂onSet D) = hsEnergy (fun x => positiveRoot (F x)) := by
  rw [← trace_integral_square]
  apply lintegral_congr_ae
  filter_upwards [hF] with x hx
  have ha : 0 ≤ F x := hx.nonneg
  have hsa : IsSelfAdjoint (positiveRoot (F x)) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  rw [hsa.star_eq,positiveRoot,CFC.sqrt_mul_sqrt_self _ ha]

/-- A common measurable version of all countably many scalar entries gives a
measurable version of each spectral column on the orbit product. -/
lemma spectralColumn_ae {B : D → FiberOp Γ k} (hB : BoundedField D B) (j : Fin k) :
    AEMeasurable (spectralColumn B j) (ampMeasure (orbitMeasure Γ D) k) := by
  let b (a c : Γ × Fin k) : D → ℂ := (hB.1 a c).mk _
  let v (z : (D × Γ × Γ) × Fin k) := b (z.1.2.1,z.2) (z.1.2.2⁻¹,j) z.1.1
  have hv : Measurable v := by
    apply measurable_from_prod_countable_left
    intro i
    apply measurable_from_prod_countable_left
    intro p
    exact (hB.1 (p.1,i) (p.2⁻¹,j)).measurable_mk
  have he : ∀ᵐ x ∂onSet D, ∀ a c : Γ × Fin k, entry (B x) a c = b a c x :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun c => (hB.1 a c).ae_eq_mk
  have h₁ : ∀ᵐ z ∂orbitMeasure Γ D, ∀ a c : Γ × Fin k,
      entry (B z.1) a c = b a c z.1 := Measure.quasiMeasurePreserving_fst.ae he
  refine ⟨v,hv,?_⟩
  have h₂ : ∀ᵐ z ∂ampMeasure (orbitMeasure Γ D) k, ∀ a c : Γ × Fin k,
      entry (B z.1.1) a c = b a c z.1.1 := Measure.quasiMeasurePreserving_fst.ae h₁
  filter_upwards [h₂] with z hz
  exact hz _ _

/-- Tonelli disintegrates the spectral product first by x and then into the
two countable labels and the finite row index. -/
lemma spectralColumn_energy {B : D → FiberOp Γ k} (hB : BoundedField D B) (j : Fin k) :
    (∫⁻ z, ‖spectralColumn B j z‖ₑ ^ 2 ∂ampMeasure (orbitMeasure Γ D) k) =
      ∫⁻ x, ∑' s : Γ, ∑' a : Γ × Fin k, ‖entry (B x) a (s,j)‖ₑ ^ 2 ∂onSet D := by
  have hm := (spectralColumn_ae hB j).eNorm.pow_const (2 : ℕ)
  unfold ampMeasure orbitMeasure at hm ⊢
  rw [lintegral_prod _ hm,lintegral_prod _ hm.lintegral_prod_right']
  apply lintegral_congr
  intro x
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable,lintegral_count]
  simp only [lintegral_count,spectralColumn]
  rw [ENNReal.tsum_comm]
  conv_rhs => rw [← (Equiv.inv Γ).tsum_eq]
  apply tsum_congr
  intro r
  rw [ENNReal.tsum_prod'] <;> rfl

/-- The sum of the spectral column energies equals the full integrated
Hilbert–Schmidt square, without a finiteness assumption. -/
lemma hsEnergy_columns {B : D → FiberOp Γ k} (hB : BoundedField D B) :
    hsEnergy B = ∑ j : Fin k,
      ∫⁻ z, ‖spectralColumn B j z‖ₑ ^ 2 ∂ampMeasure (orbitMeasure Γ D) k := by
  simp_rw [spectralColumn_energy hB]
  let b (j : Fin k) (x : D) := ∑' s : Γ, ∑' a : Γ × Fin k, ‖entry (B x) a (s,j)‖ₑ ^ 2
  have hm (j : Fin k) : AEMeasurable (b j) (onSet D) :=
    AEMeasurable.tsum fun s => AEMeasurable.tsum fun a =>
      (hB.1 a (s,j)).eNorm.pow_const (2 : ℕ)
  change hsEnergy B = ∑ j : Fin k, ∫⁻ x, b j x ∂onSet D
  rw [← (tsum_fintype (L := .unconditional (Fin k)) (fun j : Fin k => ∫⁻ x, b j x ∂onSet D)),← lintegral_tsum hm]
  unfold hsEnergy
  apply lintegral_congr
  intro x
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm] <;> rfl

/-- Removing the finite row label from a physical column recovers a genuine
square-integrable scalar kernel for each pair of indices. -/
lemma column_entry {u : Hilbert (haar Γ) k} {f : Kernels (G Γ) k} {j : Fin k}
    (h : (u : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] physicalColumn f j)
    (i : Fin k) :
    (fiberLp (haar Γ) u i : G Γ → ℂ) =ᵐ[haar Γ] f i j := by
  refine (fiberLp_ae (haar Γ) u i).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact Measure.ae_count_iff.mp hx i

/-- The column relation already implies the L² requirement in the weight definition. -/
lemma ColumnTransform.memLp {U : OrbitUnitary Γ D k} {f : Kernels (G Γ) k}
    {B : D → FiberOp Γ k} (h : ColumnTransform U f B) (i j : Fin k) :
    MemLp (f i j) 2 (haar Γ) := by
  obtain ⟨u,hu,_⟩ := h j
  exact (Lp.memLp (fiberLp (haar Γ) u i)).ae_eq (column_entry hu i)

/-- Parseval on a single physical column with all row labels included. -/
lemma column_norm {u : Hilbert (haar Γ) k} {f : Kernels (G Γ) k} {j : Fin k}
    (h : (u : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] physicalColumn f j) :
    (∑ i, (eLpNorm (f i j) 2 (haar Γ)) ^ 2) = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [← fiberLp_energy (haar Γ) u,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [← eLpNorm_congr_ae (column_entry h i),Lp.norm_def,← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top _))]

/-- Parseval for all matrix entries and a possibly noncompact base. -/
lemma ColumnTransform.energy {U : OrbitUnitary Γ D k} {f : Kernels (G Γ) k}
    {B : D → FiberOp Γ k} (h : ColumnTransform U f B) (hB : BoundedField D B) :
    (∑ i, ∑ j, (eLpNorm (f i j) 2 (haar Γ)) ^ 2) = hsEnergy B := by
  rw [Finset.sum_comm,hsEnergy_columns hB]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨u,hu,hv⟩ := h j
  rw [column_norm hu,← U.norm_map u,actualLp2_energy]
  exact lintegral_congr_ae (hv.mono fun z hz => congrArg (fun a : ℂ => ‖a‖ₑ ^ 2) hz)

/-- A represented L² column family is necessarily square integrable in the
Hilbert–Schmidt norm. -/
lemma ColumnTransform.finite {U : OrbitUnitary Γ D k} {f : Kernels (G Γ) k}
    {B : D → FiberOp Γ k} (h : ColumnTransform U f B) (hB : BoundedField D B) :
    hsEnergy B < ⊤ := by
  rw [← h.energy hB]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ =>
    lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (h.memLp i j).eLpNorm_lt_top.ne)

/-- Any square-integrable spectral column has a physical preimage under the
chosen orbit unitary, with the specified representatives. -/
lemma column_preimage (U : OrbitUnitary Γ D k) {B : D → FiberOp Γ k}
    (hB : BoundedField D B) (hfin : hsEnergy B < ⊤) (j : Fin k) :
    ∃ u : Hilbert (haar Γ) k, (U u : (D × Γ × Γ) × Fin k → ℂ)
      =ᵐ[ampMeasure (orbitMeasure Γ D) k] spectralColumn B j := by
  rw [hsEnergy_columns hB] at hfin
  have hj := ENNReal.sum_lt_top.mp hfin j (Finset.mem_univ j)
  have hm := spectralColumn_ae hB j
  have hm' : MemLp (hm.mk _) 2 (ampMeasure (orbitMeasure Γ D) k) := by
    apply memLp2_of_energy hm.measurable_mk
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hj
    filter_upwards [hm.ae_eq_mk] with z hz
    rw [hz]
  refine ⟨U.symm (hm'.toLp _),?_⟩
  rw [U.apply_symm_apply]
  exact hm'.coeFn_toLp.trans hm.ae_eq_mk.symm

/-- The exact range criterion for the L² column transform. The backward map
applies the inverse unitary once for each input index. -/
theorem columns_iff (U : OrbitUnitary Γ D k) {B : D → FiberOp Γ k}
    (hB : BoundedField D B) :
    (∃ f : Kernels (G Γ) k, ColumnTransform U f B) ↔ hsEnergy B < ⊤ := by
  constructor
  · rintro ⟨f,hf⟩
    exact hf.finite hB
  · intro hfin
    choose u hu using column_preimage U hB hfin
    exact ⟨fun i j z => u j (z,i),fun j => ⟨u j,EventuallyEq.rfl,hu j⟩⟩

/-- The inverse construction is unique up to physical Haar-null sets entry by entry. -/
lemma columns_unique {U : OrbitUnitary Γ D k} {B : D → FiberOp Γ k}
    {f g : Kernels (G Γ) k} (hf : ColumnTransform U f B) (hg : ColumnTransform U g B)
    (i j : Fin k) : f i j =ᵐ[haar Γ] g i j := by
  obtain ⟨u,hu,hu'⟩ := hf j
  obtain ⟨v,hv,hv'⟩ := hg j
  have he : u = v := U.injective (Lp.ext (hu'.trans hv'.symm))
  subst v
  exact (column_entry hu i).symm.trans (column_entry hv i)

/-- The same transform on a compactly supported continuous kernel is the
literal partial Fourier formula at the frequency βₜx and the label t s⁻¹. -/
lemma columns_integral {U : OrbitUnitary Γ D k} (hU : FourierCoordinates U)
    {f : Kernels (G Γ) k} {B : D → FiberOp Γ k} (h : ColumnTransform U f B)
    (j : Fin k) (hc : Continuous (physicalColumn f j))
    (hs : HasCompactSupport (physicalColumn f j)) :
    ∀ᵐ x ∂onSet D, ∀ t s : Γ, ∀ i : Fin k,
      entry (B x) (t,i) (s,j) =
        ∫ v, character v (beta t x.val) * f i j (v,t*s⁻¹) ∂dx d := by
  obtain ⟨u,hu,hv⟩ := h j
  filter_upwards [TraceBridge.orbit_all hv,
    TraceBridge.orbit_all (hU u (physicalColumn f j) hc hs hu)] with x hx hx'
  intro t s i
  simpa only [spectralColumn,physicalColumn,inv_inv] using
    (hx t s⁻¹ i).symm.trans (hx' t s⁻¹ i)

/-- The coordinate infimum equals the full extended trace of the positive square.
When the trace is infinite there is no admissible L² column family. -/
theorem square_coordinate_inf (U : OrbitUnitary Γ D k) {B : D → FiberOp Γ k}
    (hB : BoundedField D B) :
    (⨅ f : Kernels (G Γ) k, ⨅ _ : ColumnTransform U f B,
      ∑ i, ∑ j, (eLpNorm (f i j) 2 (haar Γ)) ^ 2) =
      ∫⁻ x, traceFiber (star (B x) * B x) ∂onSet D := by
  rw [trace_integral_square]
  apply le_antisymm
  · rcases lt_or_eq_of_le (le_top : hsEnergy B ≤ ⊤) with hf | hf
    · obtain ⟨f,h⟩ := (columns_iff U hB).mpr hf
      exact iInf_le_of_le f (iInf_le_of_le h (h.energy hB).le)
    · rw [hf]
      exact le_top
  · exact le_iInf fun _ => le_iInf fun h => (h.energy hB).ge

/-- For an actual square-root convolution whose spectral columns have been
identified, the original weight equals the positive field trace. -/
lemma weight_of_columns {U : OrbitUnitary Γ D k} {A : Op (haar Γ) k}
    {f : Kernels (G Γ) k} {B : D → FiberOp Γ k}
    (hB : BoundedField D B) (hf : ColumnTransform U f B)
    (hc : Convolution (ambient Γ) f (positiveRoot A)) :
    plancherel (ambient Γ) A = ∫⁻ x, traceFiber (star (B x) * B x) ∂onSet D := by
  rw [AmbientBridge.plancherel_eq hf.memLp hc,trace_integral_square,hf.energy hB]

/-- The physical weight is infinite precisely when its square root lacks a
square-integrable convolution kernel. This criterion is independent of coordinates. -/
lemma weight_top_iff (A : Op (haar Γ) k) :
    plancherel (ambient Γ) A = ⊤ ↔
    ¬ ∃ f : Kernels (G Γ) k, (∀ i j, MemLp (f i j) 2 (haar Γ)) ∧
      Convolution (ambient Γ) f (positiveRoot A) := by
  constructor
  · rintro ht ⟨f,hf,hc⟩
    rw [AmbientBridge.plancherel_eq hf hc] at ht
    have hh : (∑ i, ∑ j, (eLpNorm (f i j) 2 (haar Γ)) ^ 2) < ⊤ :=
      ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ =>
        lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (hf i j).eLpNorm_lt_top.ne)
    exact hh.ne ht
  · intro h
    unfold plancherel
    exact top_unique (le_iInf fun f => le_iInf fun hf => (h ⟨f,hf⟩).elim)

section DensePhysicalTests

open AmbientBridge

/-- Evaluation of a finite matrix component is continuous in the physical L² norm. -/
lemma continuous_component (j : Fin k) :
    Continuous (fun v : Hilbert (haar Γ) k => fiberLp (haar Γ) v j) := by
  let e := assembleCountEquiv (I := Fin k) (haar Γ)
  have he (v : Hilbert (haar Γ) k) : e.symm v = fiberFamily (haar Γ) v := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Lp.ext
    refine EventuallyEq.trans ?_ (assembleCountL2_ae (haar Γ) (fiberFamily (haar Γ) v)).symm
    apply (counted_ae_eq (haar Γ) (Lp.stronglyMeasurable v).measurable
      (familyFun_measurable (haar Γ) _)).mpr
    intro i
    exact (fiberLp_ae (haar Γ) v i).symm
  have hc := (_root_.lp.evalCLM ℂ (fun _ : Fin k => L Γ) 2 j).continuous.comp e.symm.continuous
  change Continuous (fun v : Hilbert (haar Γ) k => (e.symm v) j) at hc
  simp_rw [he] at hc
  exact hc

/-- Scalar correlation at a specified output point. It is continuous in both
L² arguments and only depends on the two equivalence classes. -/
def correlation (x : G Γ) (F v : L Γ) : ℂ :=
  ⟪star F,flipUnitary x v⟫_ℂ

/-- The correlation is the literal integral in the frozen convolution formula. -/
lemma correlation_eq (x : G Γ) (F v : L Γ) :
    correlation x F v = ∫ y, F y * v (mulG (invG y) x) ∂haar Γ := by
  rw [correlation,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star F,lpPullbackEquiv_ae (flipAt x) (flip_preserving x) v]
    with y hy hv
  change flipUnitary x v y = v (mulG (invG y) x) at hv
  rw [RCLike.inner_apply',hy,Pi.star_apply,hv]
  simp

/-- The pointwise correlation pairing is jointly continuous, even though
point evaluation of a general L² class need not be continuous. -/
lemma correlation_continuous (x : G Γ) :
    Continuous (fun p : L Γ × L Γ => correlation x p.1 p.2) := by
  have hIso : Isometry (fun f : L Γ => star f) := by
    apply Isometry.of_dist_eq
    intro f g
    rw [Lp.dist_def, Lp.dist_def]
    congr 1
    apply eLpNorm_congr_norm_ae
      ((Lp.stronglyMeasurable (star f)).sub (Lp.stronglyMeasurable (star g))).aestronglyMeasurable
      ((Lp.stronglyMeasurable f).sub (Lp.stronglyMeasurable g)).aestronglyMeasurable
    filter_upwards [Lp.coeFn_star f,Lp.coeFn_star g] with y h₁ h₂
    change ‖(star f : L Γ) y - (star g : L Γ) y‖ = ‖f y - g y‖
    rw [h₁,h₂,Pi.star_apply,Pi.star_apply,← star_sub,norm_star]
  exact (hIso.continuous.comp continuous_fst).inner ((flipUnitary x).continuous.comp continuous_snd)

/-- The whole physical convolution sum as a continuous function of a test vector. -/
def physicalValue {f : Kernels (G Γ) k} (hf : ∀ i j, MemLp (f i j) 2 (haar Γ))
    (z : G Γ × Fin k) (u : Hilbert (haar Γ) k) : ℂ :=
  ∑ j, correlation z.1 ((hf z.2 j).toLp (f z.2 j)) (fiberLp (haar Γ) u j)

/-- The continuous version agrees with the convolution expression at every output point. -/
lemma physicalValue_eq {f : Kernels (G Γ) k} (hf : ∀ i j, MemLp (f i j) 2 (haar Γ))
    (z : G Γ × Fin k) (u : Hilbert (haar Γ) k) :
    physicalValue hf z u =
      ∑ j : Fin k, ∫ y, f z.2 j y * u (mulG (invG y) z.1,j) ∂haar Γ := by
  apply Finset.sum_congr rfl
  intro j _
  rw [correlation_eq]
  apply integral_congr_ae
  filter_upwards [(hf z.2 j).coeFn_toLp,
    (flip_preserving z.1).quasiMeasurePreserving.ae (fiberLp_ae (haar Γ) u j)]
    with y hy hy'
  exact congrArg₂ (· * ·) hy hy'

/-- L² convergence of test vectors gives pointwise convergence of the integral sums. -/
lemma physicalValue_continuous {f : Kernels (G Γ) k}
    (hf : ∀ i j, MemLp (f i j) 2 (haar Γ)) (z : G Γ × Fin k) :
    Continuous (physicalValue hf z) := by
  apply continuous_finsetSum
  intro j _
  exact (correlation_continuous z.1).comp
    (continuous_const.prodMk (continuous_component j))

/-- Compactly supported continuous representatives are dense for the actual
amplified Haar measure, including its two discrete index spaces. -/
lemma dense_compact :
    Dense {u : Hilbert (haar Γ) k | ∃ g : G Γ × Fin k → ℂ,
      (u : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] g ∧
      HasCompactSupport g ∧ Continuous g} := by
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : IsLocallyFiniteMeasure (Measure.count : Measure Γ) :=
    ⟨fun x => ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton_self x), by simp⟩⟩
  letI : IsLocallyFiniteMeasure (Measure.count : Measure (Fin k)) :=
    ⟨fun x => ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton_self x), by simp⟩⟩
  letI : IsLocallyFiniteMeasure (volume : Measure (R407.RealMat d)) := inferInstance
  letI : IsLocallyFiniteMeasure (ampMeasure (haar Γ) k) := by
    unfold ampMeasure haar
    rw [dx_eq]
    exact (inferInstance : IsLocallyFiniteMeasure
      (((volume : Measure (R407.RealMat d)).prod (Measure.count : Measure Γ)).prod (Measure.count : Measure (Fin k))))
  exact Lp.dense_hasCompactSupport_continuous (μ := ampMeasure (haar Γ) k) (E := ℂ)
    (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))

/-- For an L² matrix kernel and a bounded operator, it suffices to verify the
literal convolution formula on continuous compactly supported test vectors. -/
theorem convolution_iff_compact {f : Kernels (G Γ) k}
    (hf : ∀ i j, MemLp (f i j) 2 (haar Γ)) (A : Op (haar Γ) k) :
    Convolution (ambient Γ) f A ↔
    ∀ (u : Hilbert (haar Γ) k) (g : G Γ × Fin k → ℂ),
      (u : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] g →
      HasCompactSupport g → Continuous g →
      ∀ᵐ z ∂ampMeasure (haar Γ) k, A u z =
        ∑ j : Fin k, ∫ y, f z.2 j y * g (mulG (invG y) z.1,j) ∂haar Γ := by
  have hv (u : Hilbert (haar Γ) k) (g : G Γ × Fin k → ℂ)
      (hu : (u : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] g)
      (z : G Γ × Fin k) :
      physicalValue hf z u =
        ∑ j : Fin k, ∫ y, f z.2 j y * g (mulG (invG y) z.1,j) ∂haar Γ := by
    rw [physicalValue_eq]
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [(flip_preserving z.1).quasiMeasurePreserving.ae
      (Measure.ae_ae_of_ae_prod hu)] with y hy
    exact congrArg (f z.2 j y * ·) (Measure.ae_count_iff.mp hy j)
  constructor
  · intro h u g hu _ _
    filter_upwards [h u] with z hz
    exact hz.trans ((physicalValue_eq hf z u).symm.trans (hv u g hu z))
  · intro h u
    obtain ⟨v,hv',hlim⟩ := mem_closure_iff_seq_limit.mp
      (dense_compact (Γ := Γ) (k := k) u)
    have hform (n : ℕ) : ∀ᵐ z ∂ampMeasure (haar Γ) k,
        A (v n) z = physicalValue hf z (v n) := by
      obtain ⟨g,hg,hs,hc⟩ := hv' n
      filter_upwards [h (v n) g hg hs hc] with z hz
      exact hz.trans (hv _ _ hg z).symm
    have hlim' : Tendsto (fun n => A (v n)) atTop (𝓝 (A u)) :=
      (A.continuous.tendsto u).comp hlim
    obtain ⟨φ,hφ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hlim').exists_seq_tendsto_ae
    filter_upwards [ha,ae_all_iff.mpr hform] with z hz hze
    have ht : Tendsto (fun n => A (v (φ n)) z) atTop (𝓝 (physicalValue hf z u)) := by
      simp_rw [hze]
      exact ((physicalValue_continuous hf z).tendsto u).comp (hlim.comp hφ.tendsto_atTop)
    exact (tendsto_nhds_unique hz ht).trans (physicalValue_eq hf z u)

end DensePhysicalTests

section Calculus

/-- Matrix entries vary continuously in the operator norm. -/
lemma continuous_entry (i j : Γ × Fin k) :
    Continuous (fun A : FiberOp Γ k => entry A i j) := by
  have he : (fun A : FiberOp Γ k => entry A i j) =
      (fun A : FiberOp Γ k => ⟪unitVec i,A (unitVec j)⟫_ℂ) :=
    funext fun A => (unitVec_inner i _).symm
  rw [he]
  exact continuous_const.inner (continuous_id.clm_apply continuous_const)

/-- Countable expansion of the inner product for the amplified counting measure. -/
lemma inner_count (u v : Hilbert (Measure.count : Measure Γ) k) :
    ⟪u,v⟫_ℂ = ∑' i : Γ × Fin k, star (u i) * v i := by
  have h (i : Γ × Fin k) : (ampMeasure (Measure.count : Measure Γ) k).real {i} = 1 := by
    simp [ampMeasure,CoordinateBridge.counts,measureReal_def]
  rw [L2.inner_def,integral_countable (L2.integrable_inner (𝕜 := ℂ) u v)]
  simp only [h,one_smul,RCLike.inner_apply,starRingEnd_apply,mul_comm]

/-- Taking the adjoint transposes and conjugates the matrix entries. -/
lemma star_entry (A : FiberOp Γ k) (i j : Γ × Fin k) :
    entry (star A) i j = star (entry A j i) := by
  have h := ContinuousLinearMap.adjoint_inner_right A (unitVec i) (unitVec j)
  calc
    _ = ⟪unitVec i,ContinuousLinearMap.adjoint A (unitVec j)⟫_ℂ :=
      (unitVec_inner i _).symm
    _ = ⟪A (unitVec i),unitVec j⟫_ℂ := h
    _ = _ := by rw [← inner_conj_symm,unitVec_inner] <;> rfl

/-- A product has the usual countable matrix coefficients. -/
lemma mul_entry (A B : FiberOp Γ k) (i j : Γ × Fin k) :
    entry (A * B) i j = ∑' l : Γ × Fin k, entry A i l * entry B l j := by
  change A (B (unitVec j)) i = _
  rw [← unitVec_inner i (A (B (unitVec j))),← ContinuousLinearMap.adjoint_inner_left,
    inner_count]
  apply tsum_congr
  intro l
  change star (entry (star A) l i) * entry B l j = _
  rw [star_entry,star_star]

/-- Weak coefficient measurability and the essential bound are preserved by adjoints. -/
lemma field_star {B : D → FiberOp Γ k} (hB : BoundedField D B) :
    BoundedField D (fun x => star (B x)) := by
  obtain ⟨C,hC⟩ := hB.2
  refine ⟨fun i j => ?_,C,?_⟩
  · simp_rw [star_entry]
    exact continuous_star.measurable.comp_aemeasurable (hB.1 j i)
  · exact hC.mono fun x hx => by
      change ‖ContinuousLinearMap.adjoint (B x)‖ ≤ C
      exact (ContinuousLinearMap.adjoint.norm_map (B x)).trans_le hx

/-- The weakly measurable essentially bounded fields are closed under multiplication. -/
lemma field_mul {A B : D → FiberOp Γ k} (hA : BoundedField D A) (hB : BoundedField D B) :
    BoundedField D (fun x => A x * B x) := by
  obtain ⟨C,hC⟩ := hA.2
  obtain ⟨L,hL⟩ := hB.2
  refine ⟨fun i j => ?_,C*L,?_⟩
  · simp_rw [mul_entry]
    exact AEMeasurable.tsum fun l => (hA.1 i l).mul (hB.1 l j)
  · filter_upwards [hC,hL] with x hx hy
    exact (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

/-- The same field class is closed under addition. -/
lemma field_add {A B : D → FiberOp Γ k} (hA : BoundedField D A) (hB : BoundedField D B) :
    BoundedField D (fun x => A x + B x) := by
  obtain ⟨C,hC⟩ := hA.2
  obtain ⟨L,hL⟩ := hB.2
  refine ⟨fun i j => ?_,C+L,?_⟩
  · have he (x : D) : entry (A x + B x) i j = entry (A x) i j + entry (B x) i j :=
      TraceBridge.amp_count_ae (P := fun l =>
        (A x (unitVec j) + B x (unitVec j)) l = A x (unitVec j) l + B x (unitVec j) l)
        (Lp.coeFn_add _ _) i
    simp_rw [he]
    exact (hA.1 i j).add (hB.1 i j)
  · filter_upwards [hC,hL] with x hx hy
    exact (norm_add_le _ _).trans (add_le_add hx hy)

/-- Polynomial evaluation uses only scalar constants, addition and multiplication. -/
lemma field_polynomial {A : D → FiberOp Γ k} (hA : BoundedField D A) (q : Polynomial ℝ) :
    BoundedField D (fun x => Polynomial.aeval (A x) q) := by
  induction q using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.aeval_C]
    exact ⟨fun _ _ => aemeasurable_const,‖algebraMap ℝ (FiberOp Γ k) a‖,
      Eventually.of_forall fun _ => le_rfl⟩
  | add p q hp hq =>
    simp only [map_add]
    exact field_add hp hq
  | monomial n a ih =>
    simp only [pow_succ,← mul_assoc]
    simp only [map_mul,Polynomial.aeval_X] at ih ⊢
    exact field_mul ih hA

/-- Uniform polynomial approximants to a continuous scalar function on the common
spectral interval of an essentially bounded field. -/
lemma approximants (C : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ q : ℕ → Polynomial ℝ,
      TendstoUniformlyOn (fun n => (q n).eval) g atTop (Icc (-C) C) := by
  choose q hq using fun n : ℕ => exists_polynomial_near_of_continuousOn (-C) C g
    hg.continuousOn (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨q,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
    with n hn
  intro x hx
  rw [dist_comm,Real.dist_eq]
  exact (hq n x hx).trans hn

/-- Continuous functional calculus for weakly measurable, essentially bounded
self-adjoint fields. Only the scalar entries are passed to the measurable limit. -/
lemma field_cfc {A : D → FiberOp Γ k} (hA : BoundedField D A)
    (hsa : ∀ᵐ x ∂onSet D, IsSelfAdjoint (A x)) {g : ℝ → ℝ} (hg : Continuous g) :
    BoundedField D (fun x => cfc g (A x)) := by
  obtain ⟨C,hC⟩ := hA.2
  obtain ⟨q,hq⟩ := approximants C hg
  have hs (x : D) (hx : ‖A x‖ ≤ C) : spectrum ℝ (A x) ⊆ Icc (-C) C := by
    intro r hr
    have h := (spectrum.norm_le_norm_of_mem hr).trans hx
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h)
  constructor
  · intro i j
    apply aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun n x => entry (Polynomial.aeval (A x) (q n)) i j)
      (fun n => (field_polynomial hA (q n)).1 i j)
    filter_upwards [hC,hsa] with x hx hax
    have ht := tendsto_cfc_fun (hq.mono (hs x hx))
      (Eventually.of_forall fun n => (q n).continuous.continuousOn)
    simp_rw [fun n => cfc_polynomial (q n) (A x) hax] at ht
    exact ((continuous_entry i j).tendsto _).comp ht
  · obtain ⟨L,hL⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨max 0 L,?_⟩
    filter_upwards [hC] with x hx
    exact norm_cfc_le (le_max_left _ _) fun r hr =>
      (hL r (hs x hx hr)).trans (le_max_right _ _)

/-- Square roots remain bounded fields without any measurability assumption in
the operator-norm topology. -/
lemma field_root {F : D → FiberOp Γ k} (hf : BoundedField D F)
    (hp : ∀ᵐ x ∂onSet D, (F x).IsPositive) :
    BoundedField D (fun x => positiveRoot (F x)) := by
  have hs : ∀ᵐ x ∂onSet D, IsSelfAdjoint (F x) :=
    hp.mono fun _ hx => IsSelfAdjoint.of_nonneg hx.nonneg
  have he : ∀ᵐ x ∂onSet D, cfc (fun t : ℝ => t ^ (1/2 : ℝ)) (F x) = positiveRoot (F x) := by
    filter_upwards [hp] with x hx
    rw [positiveRoot,CFC.sqrt_eq_rpow,CFC.rpow_eq_cfc_real hx.nonneg]
  have hb := field_cfc hf hs (g := fun t : ℝ => t ^ (1/2 : ℝ))
    (Real.continuous_rpow_const (by norm_num))
  constructor
  · intro i j
    apply (hb.1 i j).congr
    filter_upwards [he] with x hx
    rw [hx]
  · obtain ⟨C,hC⟩ := hb.2
    refine ⟨C,?_⟩
    filter_upwards [hC,he] with x hc hx
    rwa [← hx]

/-- The absolute p-th powers in the frozen norm are bounded weakly measurable
fields at every strictly positive real exponent. -/
lemma field_power {B : D → FiberOp Γ k} (hB : BoundedField D B) {p : ℝ} (hp : 0 < p) :
    BoundedField D (fun x => modulusPower (B x) p) := by
  simp_rw [fun x => DiscreteBridge.power_formula (B x) hp]
  exact field_cfc (field_mul (field_star hB) hB)
    (Eventually.of_forall fun x => IsSelfAdjoint.star_mul_self _)
    (Real.continuous_rpow_const (by positivity))

/-- The positive trace is finite exactly when the square-root field has an L²
matrix preimage. Infinite trace excludes every such preimage. -/
theorem root_columns_iff (U : OrbitUnitary Γ D k) {F : D → FiberOp Γ k}
    (hf : BoundedField D F) (hp : ∀ᵐ x ∂onSet D, (F x).IsPositive) :
    (∃ f : Kernels (G Γ) k, ColumnTransform U f (fun x => positiveRoot (F x))) ↔
      (∫⁻ x, traceFiber (F x) ∂onSet D) < ⊤ := by
  rw [trace_integral_root F hp]
  exact columns_iff U (field_root hf hp)

/-- The full extended positive trace computed from square-root columns, without
assuming it is finite. -/
theorem root_coordinate_inf (U : OrbitUnitary Γ D k) {F : D → FiberOp Γ k}
    (hf : BoundedField D F) (hp : ∀ᵐ x ∂onSet D, (F x).IsPositive) :
    (⨅ f : Kernels (G Γ) k, ⨅ _ : ColumnTransform U f (fun x => positiveRoot (F x)),
      ∑ i, ∑ j, (eLpNorm (f i j) 2 (haar Γ)) ^ 2) =
      ∫⁻ x, traceFiber (F x) ∂onSet D := by
  rw [square_coordinate_inf U (field_root hf hp),trace_integral_square,trace_integral_root F hp]

/-- For every finite positive exponent the field norm is the p-th root of
the corresponding coordinate infimum, also at infinite norm. -/
theorem norm_coordinate_inf (U : OrbitUnitary Γ D k) {B : D → FiberOp Γ k}
    (hB : BoundedField D B) {p : ℝ} (hp : 0 < p) :
    (⨅ f : Kernels (G Γ) k,
      ⨅ _ : ColumnTransform U f (fun x => positiveRoot (modulusPower (B x) p)),
        ∑ i, ∑ j, (eLpNorm (f i j) 2 (haar Γ)) ^ 2) ^ (1/p) = fieldNorm D p B := by
  have hpos : ∀ᵐ x ∂onSet D, (modulusPower (B x) p).IsPositive := by
    filter_upwards with x
    exact ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  rw [root_coordinate_inf U (field_power hB hp) hpos] <;> rfl

end Calculus
end PlancherelBridge


/- Insert after ModelBridge and PlancherelBridge inside PalomarR407. -/
namespace RepresentedCalculus

open Set ModelBridge PlancherelBridge
open scoped InnerProductSpace ComplexOrder

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 360000

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩
variable {Γ : Subgroup (SL d)} {D : Set (V d)} {k : ℕ}
variable [Countable Γ] [DiscreteTopology Γ] [SigmaFinite (onSet D)]
variable {U : OrbitUnitary Γ D k} {A B : Op (haar Γ) k} {F J : D → FiberOp Γ k}

/-- Representation can be tested on the original input Hilbert space, after
regrouping the orbit labels into a base and a single counting fiber. -/
lemma action_iff :
    Represents U A F ↔ ∀ u : Hilbert (haar Γ) k, ∀ᵐ y ∂base D Γ,
      ModelBridge.slice (W U (A u)) y = F y.1 (ModelBridge.slice (W U u) y) := by
  rw [represents_iff]
  constructor
  · intro h u
    have he := h (W U u)
    rwa [transfer_apply] at he
  · intro h u
    obtain ⟨v,rfl⟩ := (W U).surjective u
    rw [transfer_apply]
    exact h v

/-- Changing a representing field on a null set does not change its action. -/
lemma field_congr (hF : Represents U A F) (he : F =ᵐ[onSet D] J) : Represents U A J := by
  apply action_iff.mpr
  intro u
  have he' : ∀ᵐ y ∂base D Γ, F y.1 = J y.1 := Measure.quasiMeasurePreserving_fst.ae he
  filter_upwards [action_iff.mp hF u,he'] with y hy hy'
  rwa [← hy']

/-- The section inner product is the integral of the fiber inner products. -/
lemma section_inner (u v : Room D Γ k) :
    ⟪u,v⟫_ℂ = ∫ y, ⟪ModelBridge.slice u y,ModelBridge.slice v y⟫_ℂ ∂base D Γ := by
  rw [L2.inner_def,integral_prod _ (L2.integrable_inner (𝕜 := ℂ) u v)]
  apply integral_congr_ae
  filter_upwards [slice_eval u,slice_eval v] with y hu hv
  have hm (f : I Γ k → ℂ) :
      (∫ i, f i ∂ampMeasure (Measure.count : Measure Γ) k) = ∫ i, f i ∂Measure.count := by
    rw [fiber_measure]
  rw [L2.inner_def,hm]
  exact integral_congr_ae (Eventually.of_forall fun i => by
    change ⟪u (y,i),v (y,i)⟫_ℂ = ⟪slice u y i,slice v y i⟫_ℂ
    rw [hu,hv])

/-- A field on the transversal pulls back to the base with its original bound. -/
lemma pull_field (hF : BoundedField D F) :
    WField (base D Γ) (fun y => F y.1) := by
  obtain ⟨C,hC⟩ := hF.2
  exact ⟨fun i j => (hF.1 i j).comp_fst,C,Measure.quasiMeasurePreserving_fst.ae hC⟩

/-- Taking the adjoint of a represented operator takes the fiberwise adjoint. -/
theorem adjoint (ha : Represents U A F) (hf : BoundedField D F) :
    Represents U (star A) (fun x => star (F x)) := by
  obtain ⟨T,hT⟩ := realize (pull_field (field_star hf))
  have he (u : Hilbert (haar Γ) k) : W U (star A u) = T (W U u) := by
    apply ext_inner_left ℂ
    intro z
    obtain ⟨v,rfl⟩ := (W U).surjective z
    rw [(W U).inner_map_map]
    change ⟪v,ContinuousLinearMap.adjoint A u⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,← (W U).inner_map_map (A v) u,
      section_inner,section_inner]
    apply integral_congr_ae
    filter_upwards [action_iff.mp ha v,hT (W U u)] with y hy hz
    rw [hy,hz]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  apply action_iff.mpr
  intro u
  rw [he]
  exact hT _

/-- The field action respects products in operator order. -/
lemma product (ha : Represents U A F) (hb : Represents U B J) :
    Represents U (A * B) (fun x => F x * J x) := by
  apply action_iff.mpr
  intro u
  filter_upwards [action_iff.mp ha (B u),action_iff.mp hb u] with y hy hz
  change ModelBridge.slice (W U (A (B u))) y = F y.1 (J y.1 (ModelBridge.slice (W U u) y))
  rw [hy,hz]

/-- Sums of represented operators are represented by sums of their fields. -/
lemma addition (ha : Represents U A F) (hb : Represents U B J) :
    Represents U (A + B) (fun x => F x + J x) := by
  apply action_iff.mpr
  intro u
  filter_upwards [action_iff.mp ha u,action_iff.mp hb u,
    slice_add (W U (A u)) (W U (B u))] with y hy hz hw
  change slice (W U (A u + B u)) y = F y.1 (slice (W U u) y) + J y.1 (slice (W U u) y)
  rw [map_add,hw,hy,hz]

/-- Constant real polynomials act by the same scalar on every fiber. -/
lemma real_scalar (U : OrbitUnitary Γ D k) (r : ℝ) :
    Represents U (algebraMap ℝ (Op (haar Γ) k) r)
      (fun _ => algebraMap ℝ (FiberOp Γ k) r) := by
  apply action_iff.mpr
  intro u
  simp only [ContinuousLinearMap.algebraMap_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul]
  exact slice_smul _ _

/-- Polynomial evaluation commutes with the field representation. -/
lemma polynomial (ha : Represents U A F) (p : Polynomial ℝ) :
    Represents U (Polynomial.aeval A p) (fun x => Polynomial.aeval (F x) p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.aeval_C]
    exact real_scalar U a
  | add p q hp hq =>
    simp only [map_add]
    exact addition hp hq
  | monomial n a ih =>
    simp only [pow_succ,← mul_assoc]
    simp only [map_mul,Polynomial.aeval_X] at ih ⊢
    exact product ih ha

/-- Norm limits of represented operators with pointwise norm limits of the
fields still agree. Scalar subsequences suffice, with no norm measurability of F. -/
lemma limit {T : ℕ → Op (haar Γ) k} {K : ℕ → D → FiberOp Γ k}
    (h : ∀ n, Represents U (T n) (K n))
    (ht : Tendsto T atTop (𝓝 A))
    (hk : ∀ᵐ x ∂onSet D, Tendsto (fun n => K n x) atTop (𝓝 (F x))) :
    Represents U A F := by
  apply action_iff.mpr
  intro u
  have he : Continuous (fun L : Op (haar Γ) k => W U (L u)) :=
    (W U).continuous.comp (continuous_id.clm_apply continuous_const)
  have hv : Tendsto (fun n => W U (T n u)) atTop (𝓝 (W U (A u))) :=
    (he.tendsto A).comp ht
  obtain ⟨φ,hφ,hv'⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hk' : ∀ᵐ y ∂base D Γ, Tendsto (fun n => K n y.1) atTop (𝓝 (F y.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hk
  filter_upwards [hk',slice_eval (W U (A u)),sec_all hv',
    ae_all_iff.mpr (fun n => slice_eval (W U (T n u))),
    ae_all_iff.mpr (fun n => action_iff.mp (h n) u)] with y hy ha hlim hh hh'
  apply fiber_ext
  intro i
  rw [ha]
  have hc : Continuous (fun L : FiberOp Γ k => L (ModelBridge.slice (W U u) y) i) := by
    have hcont : Continuous (fun L : FiberOp Γ k =>
        ⟪unitVec i,L (ModelBridge.slice (W U u) y)⟫_ℂ) := continuous_const.inner
      (show Continuous (fun L : FiberOp Γ k => L (ModelBridge.slice (W U u) y)) from
        continuous_id.clm_apply continuous_const)
    simpa only [unitVec_inner] using hcont
  have hp : Tendsto (fun n => W U (T (φ n) u) (y,i)) atTop
      (𝓝 (F y.1 (ModelBridge.slice (W U u) y) i)) := by
    simp_rw [← hh,hh']
    exact (hc.tendsto _).comp (hy.comp hφ.tendsto_atTop)
  exact tendsto_nhds_unique (hlim i) hp

/-- Continuous functional calculus is transported by the very same unitary at
every exponent. A common compact interval controls the operator and the field. -/
theorem calculus (ha : Represents U A F) (hf : BoundedField D F) (hsa : IsSelfAdjoint A)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Represents U (cfc g A) (fun x => cfc g (F x)) := by
  have hs : ∀ᵐ x ∂onSet D, IsSelfAdjoint (F x) := by
    have h := adjoint ha hf
    rw [hsa.star_eq] at h
    exact field_unique h ha
  obtain ⟨C,hC⟩ := hf.2
  let L := max C ‖A‖
  obtain ⟨p,hp⟩ := approximants L hg
  have ht {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
      (T : Y →L[ℂ] Y) (hT : IsSelfAdjoint T) (hb : ‖T‖ ≤ L) :
      Tendsto (fun n => Polynomial.aeval T (p n)) atTop (𝓝 (cfc g T)) := by
    have hsub : spectrum ℝ T ⊆ Icc (-L) L := by
      intro r hr
      have h := (spectrum.norm_le_norm_of_mem hr).trans hb
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h)
    have h := tendsto_cfc_fun (hp.mono hsub)
      (Eventually.of_forall fun n => (p n).continuous.continuousOn)
    simp_rw [fun n => cfc_polynomial (p n) T hT] at h
    exact h
  refine limit (fun n => polynomial ha (p n)) (ht A hsa (le_max_right _ _)) ?_
  filter_upwards [hs,hC] with x hx hc
  exact ht _ hx (hc.trans (le_max_left _ _))

/-- Positive represented operators have positive fibers almost everywhere.
The argument first represents a real continuous square-root function, then
uses the adjoint product and uniqueness of representing fields. -/
theorem positive (ha : Represents U A F) (hf : BoundedField D F) (hp : A.IsPositive) :
    ∀ᵐ x ∂onSet D, (F x).IsPositive := by
  let g : ℝ → ℝ := fun t => t ^ (1 / 2 : ℝ)
  have hg : Continuous g := Real.continuous_rpow_const (by norm_num)
  have hs := IsSelfAdjoint.of_nonneg hp.nonneg
  have hr := calculus ha hf hs hg
  have hsr : ∀ᵐ x ∂onSet D, IsSelfAdjoint (F x) := by
    have h := adjoint ha hf
    rw [hs.star_eq] at h
    exact field_unique h ha
  have h := product (adjoint hr (field_cfc hf hsr hg)) hr
  have he : star (cfc g A) * cfc g A = A := by
    have hroot : cfc g A = positiveRoot A := by
      rw [positiveRoot,CFC.sqrt_eq_rpow,CFC.rpow_eq_cfc_real hp.nonneg]
    have hself : IsSelfAdjoint (positiveRoot A) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
    rw [hroot,hself.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hp.nonneg
  rw [he] at h
  filter_upwards [field_unique ha h] with x hx
  rw [hx]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mp (star_mul_self_nonneg _)

/-- Positive square roots represent the pointwise positive roots. -/
theorem root (ha : Represents U A F) (hf : BoundedField D F) (hp : A.IsPositive) :
    Represents U (positiveRoot A) (fun x => positiveRoot (F x)) := by
  have h := calculus ha hf (IsSelfAdjoint.of_nonneg hp.nonneg)
    (g := fun t : ℝ => t ^ (1 / 2 : ℝ)) (Real.continuous_rpow_const (by norm_num))
  have he : positiveRoot A = cfc (fun t : ℝ => t ^ (1 / 2 : ℝ)) A := by
    rw [positiveRoot,CFC.sqrt_eq_rpow,CFC.rpow_eq_cfc_real hp.nonneg]
  rw [he]
  apply field_congr h
  filter_upwards [positive ha hf hp] with x hx
  rw [positiveRoot,CFC.sqrt_eq_rpow,CFC.rpow_eq_cfc_real hx.nonneg]

/-- The modulus powers used in both frozen norm definitions are intertwined. -/
theorem power (ha : Represents U A F) (hf : BoundedField D F) {p : ℝ} (hp : 0 < p) :
    Represents U (modulusPower A p) (fun x => modulusPower (F x) p) := by
  have h := product (adjoint ha hf) ha
  rw [DiscreteBridge.power_formula A hp]
  simp_rw [fun x => DiscreteBridge.power_formula (F x) hp]
  exact calculus h (field_mul (field_star hf) hf) (IsSelfAdjoint.star_mul_self A)
    (Real.continuous_rpow_const (by positivity))

/-- The coordinate infimum agrees with the trace of every positive represented
field, including infinite trace. The physical convolution predicate is separate. -/
theorem positive_coordinate_weight (ha : Represents U A F) (hf : BoundedField D F)
    (hp : A.IsPositive) :
    (⨅ f : Kernels (G Γ) k, ⨅ _ : ColumnTransform U f (fun x => positiveRoot (F x)),
      ∑ i, ∑ j, (eLpNorm (f i j) 2 (haar Γ)) ^ 2) =
      ∫⁻ x, traceFiber (F x) ∂onSet D :=
  root_coordinate_inf U hf (positive ha hf hp)

end RepresentedCalculus


/- Insert inside PalomarR407. The weak integral lemma only needs Mathlib. -/

end PalomarR407
