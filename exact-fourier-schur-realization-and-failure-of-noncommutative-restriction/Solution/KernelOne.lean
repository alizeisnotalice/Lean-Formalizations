module

public import Solution.WeakConvolution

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

namespace KernelIdentification
open R407 Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 450000

section Physical
variable {Γ K : Type} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
  [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]
  {ρ : Γ →* SL d} (Q : PaperRealizationDomain ρ)

def coeff (u : AmpPhysicalHaar ρ K) (x : RealMat d) (t s : Γ × K) : ℂ :=
  actualHaarField ρ (u t.2 s.2) x t.1 s.1

lemma coeff_meas (u : AmpPhysicalHaar ρ K) (t s : Γ × K) :
    Measurable (fun x => coeff u x t s) :=
  (Lp.stronglyMeasurable (partialCoefficients d (actualHaarToProduct ρ (u t.2 s.2))
    (t.1*s.1⁻¹))).measurable.comp (realDualAct_measurable ρ t.1)

/-- A column identity in the old orbit space. In particular this is tested
    on every finite-measure cell and every matrix label. -/
def Linked (u : AmpPhysicalHaar ρ K) (T : OrbitOp (Γ := Γ × K) Q.D) : Prop :=
  ∀ (S : localizedE d) (s : Γ × K), ∀ᵐ z ∂orbitProductMeasure (Γ := Γ × K) Q.D,
    T (orbitLocalBasis Q.D Q.hD S.val S.property.1 S.property.2 s) z =
      if z.1.1.val ∈ S.val ∧ z.2 = 1 then coeff u z.1.1.val z.1.2 s else 0

variable {Q} {u v : AmpPhysicalHaar ρ K} {T R : OrbitOp (Γ := Γ × K) Q.D}

lemma lift_all {L : Type} [Group L] [Countable L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {D : Set (RealMat d)} [SigmaFinite (orbitDomainMeasure D)]
    {P : (D × L) × L → Prop} (h : ∀ᵐ x ∂orbitDomainMeasure D, ∀ t r, P ((x,t),r)) :
    ∀ᵐ z ∂orbitProductMeasure (Γ := L) D, P z := by
  have h' : ∀ᵐ y ∂(orbitDomainMeasure D).prod (Measure.count : Measure L),
      ∀ t r, P ((y.1,t),r) := Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h'] with z hz
  exact hz z.1.2 z.2

lemma lower_all {L : Type} [Group L] [Countable L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {D : Set (RealMat d)} [SigmaFinite (orbitDomainMeasure D)]
    {P : (D × L) × L → Prop} (h : ∀ᵐ z ∂orbitProductMeasure (Γ := L) D, P z) :
    ∀ᵐ x ∂orbitDomainMeasure D, ∀ t r, P ((x,t),r) := by
  have h' : ∀ᵐ y ∂(orbitDomainMeasure D).prod (Measure.count : Measure L),
      ∀ r, P (y,r) := (Measure.ae_ae_of_ae_prod h).mono fun _ hy => Measure.ae_count_iff.mp hy
  exact (Measure.ae_ae_of_ae_prod h').mono fun _ hx => Measure.ae_count_iff.mp hx

lemma Linked.sub (h : Linked Q u T) (g : Linked Q v R) : Linked Q (u-v) (T-R) := by
  letI := orbitDomain_sigmaFinite Q.D Q.hD
  intro S s
  let b := orbitLocalBasis Q.D Q.hD S.val S.property.1 S.property.2 s
  have hc (t : Γ × K) : ∀ᵐ x ∂orbitDomainMeasure Q.D,
      coeff (u-v) x.val t s = coeff u x.val t s - coeff v x.val t s := by
    have he := actualHaarField_add ρ ((u-v) t.2 s.2) (v t.2 s.2) t.1 s.1
    simp only [Pi.sub_apply,sub_add_cancel] at he
    filter_upwards [(orbitDomain_subtype_preserving Q.D Q.hD).quasiMeasurePreserving.ae
      (ae_mono Measure.restrict_le_self he)] with x hx
    exact eq_sub_iff_add_eq.mpr hx.symm
  apply lift_all
  filter_upwards [lower_all (h S s),lower_all (g S s),lower_all (Lp.coeFn_sub (T b) (R b)),
    ae_all_iff.mpr hc] with x hx hy hz hw
  intro t r
  change (T b - R b) ((x,t),r) = _
  rw [hz]
  change T b ((x,t),r) - R b ((x,t),r) = _
  simp only [b,hx,hy,hw]
  split <;> simp

lemma linked_simple (Q : PaperRealizationDomain ρ) (q : FiniteCoreSimple (Γ := Γ × K) Q.D) :
    Linked Q (ampHaarCoreMap Q.D Q.hD ρ Q.hdis Q.e Q.he q) (coreSimpleOp Q.D Q.hD q.val) := by
  letI := orbitDomain_sigmaFinite Q.D Q.hD
  intro S s
  have hc (t : Γ × K) : ∀ᵐ x ∂orbitDomainMeasure Q.D,
      coeff (ampHaarCoreMap Q.D Q.hD ρ Q.hdis Q.e Q.he q) x.val t s = q.val x (t,s) := by
    have h := actualHaarCoreVector_spec ρ Q.D Q.hD Q.e Q.he Q.hdis
      (ampSimpleSlice Q.D t.2 s.2 q) t.1 s.1
    filter_upwards [(orbitDomain_subtype_preserving Q.D Q.hD).quasiMeasurePreserving.ae h]
      with x hx
    rw [coreRawField_inside] at hx
    exact hx
  apply lift_all
  filter_upwards [lower_all (coreSimpleOp_localBasis_ae Q.D Q.hD q.val S.val
    S.property.1 S.property.2 s),ae_all_iff.mpr hc] with x hx hy
  intro t r
  rw [hx,hy]
  by_cases hh : x.val ∈ S.val ∧ r = 1 <;> simp [hh]

/-- No trace finiteness is assumed in this formula. -/
lemma Linked.square (h : Linked Q u T) :
    actualTraceMoment Q.D Q.hD 2 T =
      ∫⁻ x in Q.D, ∑' s : Γ × K, ∑' t : Γ × K, ‖coeff u x t s‖ₑ ^ 2 ∂volume := by
  have hInner (b : orbitHilbert (Γ := Γ × K) Q.D) :
      (⟪b,(star T * T) b⟫_ℂ).re = ‖T b‖ ^ 2 := by
    change (⟪b,ContinuousLinearMap.adjoint T (T b)⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    change Complex.re ((↑(‖T b‖ : ℝ) : ℂ) ^ (2 : ℕ)) = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  have hb (S : localizedE d) (s : Γ × K) :
      ENNReal.ofReal (‖T (orbitLocalBasis Q.D Q.hD S.val S.property.1 S.property.2 s)‖ ^ 2) =
      ∫⁻ x in Q.D ∩ S.val, ∑' t : Γ × K, ‖coeff u x t s‖ₑ ^ 2 ∂volume := by
    rw [ModelBridge.l2_energy,← localBasis_field_energy Q.D Q.hD
      (fun x t => coeff u x t s) (fun t => coeff_meas u t s) S.val S.property.1]
    exact lintegral_congr_ae ((h S s).mono fun z hz =>
      by
        by_cases hh : z.1.1.val ∈ S.val ∧ z.2 = 1
        · simp only [if_pos hh] at hz ⊢
          exact congrArg (fun c : ℂ => ‖c‖ₑ ^ 2) hz
        · simp only [if_neg hh] at hz ⊢
          exact congrArg (fun c : ℂ => ‖c‖ₑ ^ 2) hz)
  have hm (s : Γ × K) : Measurable (fun x => ∑' t : Γ × K, ‖coeff u x t s‖ₑ ^ 2) :=
    Measurable.tsum fun t => (coeff_meas u t s).eNorm.pow_const (2 : ℕ)
  rw [actualMoment_two,localizedTraceWeight]
  simp_rw [hInner,hb]
  rw [iSup_comm]
  have hi (F : Finset (Γ × K)) :
      (⨆ S : localizedE d, ∑ s ∈ F, ∫⁻ x in Q.D ∩ S.val,
        ∑' t : Γ × K, ‖coeff u x t s‖ₑ ^ 2 ∂volume) =
      ∑ s ∈ F, ∫⁻ x in Q.D, ∑' t : Γ × K, ‖coeff u x t s‖ₑ ^ 2 ∂volume := by
    simp_rw [← lintegral_finsetSum F (fun s _ => hm s)]
    exact localized_integral_sup Q.D _ (Finset.measurable_sum F (fun s _ => hm s))
  simp_rw [hi,← ENNReal.tsum_eq_iSup_sum,← lintegral_tsum (fun s => (hm s).aemeasurable)]

lemma Linked.norm_le (h : Linked Q u T) :
    ‖u‖ ≤ actualTracePNorm Q.D Q.hD 2 T := by
  have h0 : 0 ≤ actualTracePNorm Q.D Q.hD 2 T := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have he (x : RealMat d) :
      (∑' s : Γ × K, ∑' t : Γ × K, ‖coeff u x t s‖ₑ ^ 2) =
      ∑ j : K, ∑ i : K, ∑' s : Γ, ∑' t : Γ, ‖actualHaarField ρ (u i j) x t s‖ₑ ^ 2 := by
    have splitSum (g : Γ × K → ℝ≥0∞) :
        (∑' z, g z) = ∑ i : K, ∑' t : Γ, g (t,i) := by
      rw [ENNReal.tsum_prod',ENNReal.tsum_comm,tsum_fintype]
    rw [splitSum]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [splitSum]
    conv_rhs => rw [← tsum_fintype (L := .unconditional K),ENNReal.tsum_comm]
    simp only [tsum_fintype,coeff]
  have hm (i j : K) : Measurable (fun x =>
      ∑' s : Γ, ∑' t : Γ, ‖actualHaarField ρ (u i j) x t s‖ₑ ^ 2) :=
    Measurable.tsum fun s => Measurable.tsum fun t =>
      (coeff_meas u (t,i) (s,j)).eNorm.pow_const (2 : ℕ)
  have hpl (i j : K) : (∫⁻ x in Q.D, ∑' s : Γ, ∑' t : Γ,
      ‖actualHaarField ρ (u i j) x t s‖ₑ ^ 2 ∂volume) = ENNReal.ofReal (‖u i j‖ ^ 2) := by
    have he' := actual_Plancherel_field ρ Q.D Q.hdis (actualHaarToProduct ρ (u i j))
    rw [LinearIsometryEquiv.norm_map] at he'
    refine Eq.trans (lintegral_congr fun x => ENNReal.tsum_comm) he'
  have hsq : actualTraceMoment Q.D Q.hD 2 T =
      ∑ j : K, ∑ i : K, ENNReal.ofReal (‖u i j‖ ^ 2) := by
    rw [h.square]
    simp_rw [he]
    rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun i _ => hm i j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [lintegral_finsetSum _ (fun i _ => hm i j)]
    exact Finset.sum_congr rfl fun i _ => hpl i j
  have hfin : actualTraceMoment Q.D Q.hD 2 T ≠ ⊤ := by
    rw [hsq]
    exact (ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  apply (pi_norm_le_iff_of_nonneg h0).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg h0).mpr
  intro j
  have hb : ENNReal.ofReal (‖u i j‖ ^ 2) ≤ actualTraceMoment Q.D Q.hD 2 T := by
    rw [hsq]
    exact (Finset.single_le_sum (f := fun i => ENNReal.ofReal (‖u i j‖ ^ 2))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j : K => ∑ i : K, ENNReal.ofReal (‖u i j‖ ^ 2)) (fun _ _ => zero_le) (Finset.mem_univ j))
  have hb' := ENNReal.toReal_mono hfin hb
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hb'
  unfold actualTracePNorm
  rw [← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg).mpr hb'

variable (p : ℝ) [Fact (1 ≤ p)]

lemma Linked.graph (h : Linked Q u T) (hT : T ∈ TrueOrbitVNSet Q.D Q.hD)
    (hf : actualTraceMoment Q.D Q.hD p T ≠ ⊤)
    (h2 : actualTraceMoment Q.D Q.hD 2 T ≠ ⊤) :
    (u,(show ActualTraceLpCompletion (Γ := Γ × K) Q.D Q.hD p from
      UniformSpace.Completion.coe' (⟨T,hT,hf⟩ : ActualTraceLpCore (Γ := Γ × K) Q.D Q.hD p))) ∈
      ampActualCommonGraph (K := K) Q.D Q.hD ρ Q.hdis Q.e Q.he p := by
  change _ ∈ closure ((LinearMap.range (ampActualHaarTracePair (K := K)
    Q.D Q.hD ρ Q.hdis Q.e Q.he p)) :
      Set (AmpPhysicalHaar ρ K × ActualTraceLpCompletion (Γ := Γ × K) Q.D Q.hD p))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q,hp,hq⟩ := actual_joint_simple_density Q.D Q.hD T hT p 2
    (Fact.out : 1 ≤ p) (by norm_num) hf h2 hε
  refine ⟨ampActualHaarTracePair Q.D Q.hD ρ Q.hdis Q.e Q.he p q,⟨q,rfl⟩,?_⟩
  rw [dist_eq_norm]
  let X : ActualTraceLpCore (Γ := Γ × K) Q.D Q.hD p := ⟨T,hT,hf⟩
  change max ‖u - ampHaarCoreMap Q.D Q.hD ρ Q.hdis Q.e Q.he q‖
    ‖UniformSpace.Completion.coe' X -
      UniformSpace.Completion.coe' (coreSimpleTraceMap Q.D Q.hD p q)‖ < ε
  refine max_lt_iff.mpr ⟨(h.sub (linked_simple Q q)).norm_le.trans_lt hq,?_⟩
  rw [← UniformSpace.Completion.coe_sub,UniformSpace.Completion.norm_coe]
  exact hp


lemma Linked.local_inner (h : Linked Q u T) (S : localizedE d) (t s : Γ × K) :
    ⟪orbitLocalBasis Q.D Q.hD S.val S.property.1 S.property.2 t,
      T (orbitLocalBasis Q.D Q.hD S.val S.property.1 S.property.2 s)⟫_ℂ =
    ⟪orbitCellBasis Q.D Q.hD S.val S.property.1 S.property.2 t.1 s.1⁻¹,
      actualOrbitHilbertEquiv ρ Q.D Q.hD Q.hDX Q.hU Q.hdis (u t.2 s.2)⟫_ℂ := by
  let b := fun x : Q.D => coeff u x.val t s
  have hm : Measurable b := (coeff_meas u t s).comp measurable_subtype_coe
  rw [L2.inner_def,L2.inner_def]
  trans ∫ x in ((↑) : Q.D → RealMat d) ⁻¹' S.val, b x ∂orbitDomainMeasure Q.D
  · rw [← orbitCellIntegral_eq Q.D Q.hD S.val S.property.1 t 1 b hm]
    apply integral_congr_ae
    filter_upwards [orbitLocalBasis_ae Q.D Q.hD S.val S.property.1 S.property.2 t,h S s]
      with z hz hz'
    rw [hz,hz']
    by_cases hx : z.1.1.val ∈ S.val <;> by_cases ht : z.1.2 = t <;>
      by_cases hr : z.2 = 1 <;> simp [localizedBasisSet,hx,ht,hr,b]
  · rw [← orbitCellIntegral_eq Q.D Q.hD S.val S.property.1 t.1 s.1⁻¹ b hm]
    apply integral_congr_ae
    filter_upwards [orbitCellBasis_ae Q.D Q.hD S.val S.property.1 S.property.2 t.1 s.1⁻¹,
      actualOrbitField_ae Q.D Q.hD ρ Q.hDX Q.hU Q.hdis (u t.2 s.2)] with z hz hz'
    rw [hz,hz']
    by_cases hx : z.1.1.val ∈ S.val <;> by_cases ht : z.1.2 = t.1 <;>
      by_cases hr : z.2 = s.1⁻¹ <;> simp [orbitCellSet,hx,ht,hr,b,coeff]

lemma Linked.avg (h : Linked Q u T) (S : localizedE d) (F : Finset (Γ × K))
    (h0 : volume (Q.D ∩ S.val) ≠ 0)
    {X : ActualTraceLpCompletion (Γ := Γ × K) Q.D Q.hD p}
    (hg : (u,X) ∈ ampActualCommonGraph Q.D Q.hD ρ Q.hdis Q.e Q.he p) :
    localTraceAverageL Q.D Q.hD p S.val S.property.1 S.property.2 F h0 X =
    matrixToSchattenL p F (localAverageCompression Q.D Q.hD S.val S.property.1
      S.property.2 (Function.Embedding.subtype (fun t => t ∈ F)) T) := by
  rw [← ampCommonGraph_localAverage Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p
    S.val S.property.1 S.property.2 F h0 u X hg]
  change matrixToSchattenL p F (ampHaarAverageMatrix Q.D Q.hD ρ Q.hDX Q.hU Q.hdis
    S.val S.property.1 S.property.2 F u) = _
  congr 1
  ext i j
  change ((volume (Q.D ∩ S.val)).toReal⁻¹ : ℂ) * _ =
    ⟪normalizedOrbitLocalBasis Q.D Q.hD S.val S.property.1 S.property.2 i.val,
      T (normalizedOrbitLocalBasis Q.D Q.hD S.val S.property.1 S.property.2 j.val)⟫_ℂ
  unfold normalizedOrbitLocalBasis
  rw [map_smul,inner_smul_left,inner_smul_right,h.local_inner S i.val j.val]
  let a := Real.sqrt (volume (Q.D ∩ S.val)).toReal
  have ha : a^2 = (volume (Q.D ∩ S.val)).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  change ((volume (Q.D ∩ S.val)).toReal : ℂ)⁻¹ * _ =
    (starRingEnd ℂ ((a:ℂ)⁻¹)) * ((a:ℂ)⁻¹ * _)
  rw [show starRingEnd ℂ ((a:ℂ)⁻¹) = (a:ℂ)⁻¹ by simp [Complex.star_def],
    ← mul_assoc,← mul_inv,← pow_two,← Complex.ofReal_pow,ha]

/-- The finite partition is independent of the output of the graph.
    The weights are the unnormalized volumes, even for the amplified algebra. -/
lemma partition_budget {J : Type} [Fintype J] (Q : PaperRealizationDomain ρ)
    (W : J → localizedE d) (hw : Pairwise (fun i j => Disjoint (W i).val (W j).val))
    (hd : ∀ i, (W i).val ⊆ Q.D) (F : Finset (Γ × K))
    (X : ActualTraceLpCompletion (Γ := Γ × K) Q.D Q.hD p) :
    let L (i : J) := if h : volume (Q.D ∩ (W i).val) ≠ 0 then
      localTraceAverageL Q.D Q.hD p (W i).val (W i).property.1 (W i).property.2 F h
      else 0
    ∑ i : J, volume (W i).val * ENNReal.ofReal (‖L i X‖ ^ p) ≤ ENNReal.ofReal (‖X‖ ^ p) := by
  intro L
  refine UniformSpace.Completion.induction_on X ?_ ?_
  · apply isClosed_le
    · apply continuous_finsetSum
      intro i _
      exact (ENNReal.continuous_const_mul (W i).property.2.ne).comp
        (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const
          (by linarith [(Fact.out : 1 ≤ p)])).comp (L i).continuous.norm))
    · exact ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const
        (by linarith [(Fact.out : 1 ≤ p)])).comp continuous_norm)
  · intro x
    let A (i : J) := localTraceAverageMatrix Q.D Q.hD p (W i).val (W i).property.1
      (W i).property.2 F x
    have hb := partitionAverage_trace_budget Q.D Q.hD (Function.Embedding.subtype
      (fun t => t ∈ F)) Finset.univ W hw hd x.val x.property.1 A
      (fun i _ _ => rfl) (Fact.out : 1 ≤ p)
    rw [UniformSpace.Completion.norm_coe]
    change _ ≤ ENNReal.ofReal ((actualTracePNorm Q.D Q.hD p x.val) ^ p)
    rw [actualTracePNorm_pow Q.D Q.hD (zero_lt_one.trans_le (Fact.out : 1 ≤ p)),
      ENNReal.ofReal_toReal x.property.2]
    refine le_trans (le_of_eq ?_) hb
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : volume (W i).val = 0
    · simp [hz]
    have hn : volume (Q.D ∩ (W i).val) ≠ 0 := by rw [inter_eq_right.mpr (hd i)]; exact hz
    unfold L
    rw [dif_pos hn,localTraceAverageL_on_core]
    change _ * ENNReal.ofReal (‖matrixToSchattenL p F (A i)‖ ^ p) = _
    rw [matrixToSchattenL_norm] <;> rfl

/-- Strong-star lower semicontinuity transfers the graph budget to all
    finite corners. This direction does not suppose a finite p-moment. -/
lemma Linked.moment_le (h : Linked Q u T) (hT : T ∈ TrueOrbitVNSet Q.D Q.hD)
    {X : ActualTraceLpCompletion (Γ := Γ × K) Q.D Q.hD p}
    (hg : (u,X) ∈ ampActualCommonGraph Q.D Q.hD ρ Q.hdis Q.e Q.he p) :
    actualTraceMoment Q.D Q.hD p T ≤ ENNReal.ofReal (‖X‖ ^ p) := by
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  obtain ⟨R,hR,hr,hrs,hRF,_⟩ := actual_strongStar_average_sequence Q.D Q.hD T hT
  apply (actualTraceMoment_le_iSup_strongStar Q.D Q.hD atTop R T
    (by positivity : 0 ≤ ‖T‖ + 1) hp (Eventually.of_forall hR) (by linarith) hr hrs).trans
  apply iSup_le
  intro n
  obtain ⟨q,hq⟩ := hRF n
  let E := orbitExhaustionSet Q.D n
  let hE := orbitExhaustionSet_measurable Q.D Q.hD n
  let hEf := orbitExhaustionSet_finite Q.D n
  let F := orbitExhaustionLabels (Γ := Γ × K) n
  let ι : F ↪ Γ × K := Function.Embedding.subtype (fun i => i ∈ F)
  let W := cornerCellLocalized Q.D Q.hD E hE hEf q
  let A := averagingMatrixField Q.D Q.hD E hE hEf ι T q
  have hd (i : q.range) : (W i).val ⊆ Q.D := fun _ hx =>
    (simpleCornerCell_sub Q.D E q i hx).1
  have hw : Pairwise (fun i j => Disjoint (W i).val (W j).val) :=
    simpleCornerCell_disjoint Q.D E q
  unfold actualTraceMoment
  rw [hq,actual_simpleBlock_traceMoment Q.D Q.hD ι (simpleCornerCell Q.D E q)
    (simpleCornerCell_measurable Q.D Q.hD E hE q) hw A hp hd (fun i => (W i).property.2)]
  refine le_trans (le_of_eq ?_) (partition_budget p Q W hw hd F X)
  apply Finset.sum_congr rfl
  intro i _
  change volume (W i).val * ENNReal.ofReal ((finiteSchatten p (A i)) ^ p) =
    volume (W i).val * _
  by_cases hz : volume (W i).val = 0
  · rw [hz,zero_mul,zero_mul]
  have hn : volume (Q.D ∩ (W i).val) ≠ 0 := by rw [inter_eq_right.mpr (hd i)]; exact hz
  have ha : A i = localAverageCompression Q.D Q.hD (W i).val (W i).property.1
      (W i).property.2 ι T := by
    unfold A averagingMatrixField
    rw [if_pos hz]
  rw [ha]
  change volume (W i).val * ENNReal.ofReal ((finiteSchatten p _) ^ p) =
    volume (W i).val * ENNReal.ofReal (‖(if h : volume (Q.D ∩ (W i).val) ≠ 0 then
      localTraceAverageL Q.D Q.hD p (W i).val (W i).property.1 (W i).property.2 F h else 0) X‖ ^ p)
  rw [dif_pos hn,h.avg p (W i) F hn hg,matrixToSchattenL_norm] <;> rfl

lemma Linked.gauge (h : Linked Q u T) (hT : T ∈ TrueOrbitVNSet Q.D Q.hD)
    (h2 : actualTraceMoment Q.D Q.hD 2 T ≠ ⊤) {k : ℕ} {f : Kernels (RealMat d × Γ) k}
    (a : Fin k ≃ K) (hu : GraphKernels.Rep ρ a u f) :
    GraphKernels.gauge ρ a Q.D Q.hD Q.hdis Q.e Q.he p f =
      actualTraceMoment Q.D Q.hD p T ^ (1 / p) := by
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  by_cases hf : actualTraceMoment Q.D Q.hD p T = ⊤
  · rw [hf,ENNReal.top_rpow_of_pos (by positivity)]
    by_contra hn
    obtain ⟨v,hv,X,hg⟩ := (GraphKernels.finite ρ a Q.D Q.hD Q.hdis Q.e Q.he p f).mp
      (lt_top_iff_ne_top.mpr hn)
    obtain rfl := GraphKernels.unique ρ a hu hv
    exact (lt_top_iff_ne_top.mp ((h.moment_le p hT hg).trans_lt ENNReal.ofReal_lt_top)) hf
  · rw [GraphKernels.gauge_eq ρ a Q.D Q.hD Q.hDX Q.hU Q.hdis Q.e Q.he p hu
      (h.graph p hT hf h2),UniformSpace.Completion.norm_coe]
    change ENNReal.ofReal (actualTracePNorm Q.D Q.hD p T) = _
    rw [actualTracePNorm,← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by positivity),ENNReal.ofReal_toReal hf]

end Physical
end KernelIdentification


/- Orbit operators on the old representation, including its extra finite multiplicity. -/
namespace KernelIdentification
open R407 Set ModelBridge PlancherelBridge
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 450000

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩
variable {Γ : Subgroup (SL d)} [DiscreteTopology Γ] [Countable Γ]
  {K : Type} [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]
  {D : Set (V d)} {k : ℕ}

lemma onSet_eq (D : Set (V d)) : onSet D = orbitDomainMeasure D := by
  unfold onSet orbitDomainMeasure
  rw [dx_eq] <;> rfl

def rename (a : Fin k ≃ K) : I Γ k ≃ Γ × K := Equiv.prodCongr (Equiv.refl Γ) a

lemma count_perm {A B : Type} [Countable A] [Countable B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (e : A ≃ B) :
    MeasurePreserving e Measure.count Measure.count := by
  refine ⟨measurable_of_countable _,?_⟩
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b),
    show (e ⁻¹' {b} : Set A) = {e.symm b} by ext x; simp [Equiv.eq_symm_apply],
    Measure.count_singleton,Measure.count_singleton]

variable (a : Fin k ≃ K)

abbrev bigBase (D : Set (V d)) (Γ : Subgroup (SL d)) (K : Type)
    [MeasurableSpace K] := (orbitDomainMeasure D).prod (Measure.count : Measure (Γ × K))

def layout (D : Set (V d)) (Γ : Subgroup (SL d)) [Countable Γ] :
    ((D × (Γ × K)) × I Γ k) ≃ᵐ ((D × (Γ × K)) × (Γ × K)) where
  toFun z := ((z.1.1,rename a z.2),z.1.2)
  invFun z := ((z.1.1,z.2),(rename a).symm z.1.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    letI : Countable (I Γ k) := inferInstanceAs (Countable (Γ × Fin k))
    change Measurable (fun z : (D × (Γ × K)) × I Γ k => ((z.1.1,rename a z.2),z.1.2))
    exact (measurable_fst.fst.prodMk
      ((measurable_of_countable (rename (Γ := Γ) a)).comp measurable_snd)).prodMk measurable_fst.snd
  measurable_invFun := by
    letI : Countable (Γ × K) := inferInstanceAs (Countable (Γ × K))
    change Measurable (fun z : (D × (Γ × K)) × (Γ × K) => ((z.1.1,z.2),(rename a).symm z.1.2))
    exact (measurable_fst.fst.prodMk measurable_snd).prodMk
      ((measurable_of_countable (rename (Γ := Γ) a).symm).comp measurable_fst.snd)

variable [SigmaFinite (orbitDomainMeasure D)]

lemma layout_pres :
    MeasurePreserving (layout a D Γ) ((bigBase D Γ K).prod Measure.count)
      (orbitProductMeasure (Γ := Γ × K) D) := by
  let μ := orbitDomainMeasure D
  let ν := (Measure.count : Measure (Γ × K))
  have h₁ := (MeasurePreserving.id (μ.prod ν)).prod (count_perm (rename (Γ := Γ) a))
  have h₂ := measurePreserving_prodAssoc μ ν ν
  have h₃ := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ν))
  exact (h₂.symm MeasurableEquiv.prodAssoc).comp (h₃.comp (h₂.comp h₁))

def sections : orbitHilbert (Γ := Γ × K) D ≃ₗᵢ[ℂ] Sec (bigBase D Γ K) Γ k :=
  lpPullbackEquiv (layout a D Γ) (layout_pres a)

lemma read (u : orbitHilbert (Γ := Γ × K) D) :
    ∀ᵐ y ∂bigBase D Γ K, ∀ i : I Γ k, slice (sections a u) y i =
      u ((y.1,rename a i),y.2) := by
  filter_upwards [slice_eval (sections a u),
    sec_all (lpPullbackEquiv_ae (layout a D Γ) (layout_pres a) u)] with y hy he
  exact fun i => (hy i).trans (he i)

def Acts (T : OrbitOp (Γ := Γ × K) D) (F : D → FiberOp Γ k) : Prop :=
  ∀ u, ∀ᵐ y ∂bigBase D Γ K, slice (sections a (T u)) y = F y.1 (slice (sections a u) y)

variable {a} {T R : OrbitOp (Γ := Γ × K) D} {F J : D → FiberOp Γ k}

lemma acts_exists (a : Fin k ≃ K) (hf : BoundedField D F) :
    ∃ T : OrbitOp (Γ := Γ × K) D, Acts a T F := by
  unfold BoundedField at hf
  rw [onSet_eq] at hf
  obtain ⟨C,hC⟩ := hf.2
  have hw : WField (bigBase D Γ K) (fun y => F y.1) :=
    ⟨fun i j => (hf.1 i j).comp_fst,C,Measure.quasiMeasurePreserving_fst.ae hC⟩
  obtain ⟨A,hA⟩ := realize hw
  refine ⟨(sections a).conjStarAlgEquiv.symm A,?_⟩
  intro u
  change ∀ᵐ y ∂bigBase D Γ K,
    slice (sections a ((sections a).symm (A (sections a u)))) y = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hA _

lemma Acts.rows (h : Acts a T F) (u : orbitHilbert (Γ := Γ × K) D) :
    ∀ᵐ x ∂orbitDomainMeasure D, ∀ t r : Γ × K, T u ((x,t),r) =
      ∑' s : Γ × K, entry (F x) ((rename a).symm t) ((rename a).symm s) * u ((x,s),r) := by
  have hh : ∀ᵐ y ∂bigBase D Γ K, ∀ t : Γ × K, T u ((y.1,t),y.2) =
      ∑' s : Γ × K, entry (F y.1) ((rename a).symm t) ((rename a).symm s) * u ((y.1,s),y.2) := by
    filter_upwards [read a u,read a (T u),h u] with y hu hv hy
    intro t
    obtain ⟨i,rfl⟩ := (rename (Γ := Γ) a).surjective t
    rw [← hv,hy,row,← (rename (Γ := Γ) a).tsum_eq]
    exact tsum_congr fun j => by rw [hu,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
  exact fun t r => Measure.ae_count_iff.mp hx r t

lemma Acts.column (h : Acts a T F) (hd : MeasurableSet D) (S : localizedE d) (s : Γ × K) :
    ∀ᵐ x ∂orbitDomainMeasure D, ∀ t r : Γ × K,
      T (orbitLocalBasis D hd S.val S.property.1 S.property.2 s) ((x,t),r) =
        if x.val ∈ S.val ∧ r = 1 then entry (F x) ((rename a).symm t) ((rename a).symm s)
        else 0 := by
  filter_upwards [h.rows (orbitLocalBasis D hd S.val S.property.1 S.property.2 s),
    lower_all (orbitLocalBasis_ae D hd S.val S.property.1 S.property.2 s)] with x hx hb
  intro t r
  rw [hx,tsum_eq_single s]
  · rw [hb]
    by_cases h₁ : x.val ∈ S.val <;> by_cases h₂ : r = 1 <;> simp [localizedBasisSet,h₁,h₂]
  · intro j hj
    rw [hb]
    simp [localizedBasisSet,hj]

lemma Acts.tensor_corner (h : Acts a T F) (hd : MeasurableSet D) (hf : BoundedField D F)
    (t s : Γ × K) :
    orbitQ D hd t * T * orbitQ D hd s ∈ tensorUnitSet (Γ := Γ × K) D hd := by
  let i := (rename (Γ := Γ) a).symm t
  let j := (rename (Γ := Γ) a).symm s
  let b (x : D) := entry (F x) i j
  unfold BoundedField at hf
  rw [onSet_eq] at hf
  obtain ⟨C,hC⟩ := hf.2
  let M := max 0 C * ‖unitVec i‖ * ‖unitVec j‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hb : ∀ᵐ x ∂orbitDomainMeasure D, ‖b x‖ ≤ M := by
    filter_upwards [hC] with x hx
    unfold b entry
    rw [← inner_unit]
    refine (norm_inner_le_norm _ _).trans ?_
    have hle := (F x).le_of_opNorm_le (hx.trans (le_max_right 0 C)) (unitVec j)
    unfold M
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by ring)
  obtain ⟨v,hv,he⟩ := hf.1 i j
  let c (x : D) := if ‖v x‖ ≤ M then v x else 0
  have hc : Measurable c := hv.ite (measurableSet_le hv.norm measurable_const) measurable_const
  have hcb (x : D) : ‖c x‖ ≤ M := by
    unfold c
    split
    · assumption
    · rwa [norm_zero]
  refine ⟨c,hc,M,hM,hcb,t,s,?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  apply lift_all
  filter_upwards [h.rows (orbitQ D hd s u),
    lower_all (orbitQ_ae D hd t (T (orbitQ D hd s u))),lower_all (orbitQ_ae D hd s u),
    lower_all (orbitMatrixUnit_ae D hd c hc hM hcb t s u),he,hb] with x hx ht hs hm he' hb'
  intro l r
  change orbitQ D hd t (T (orbitQ D hd s u)) ((x,l),r) =
    orbitMatrixUnit D hd c hc hM hcb t s u ((x,l),r)
  rw [ht,hm]
  by_cases hl : l = t
  · subst l
    simp only [if_true, hx,eq_self_iff_true]
    rw [tsum_eq_single s]
    · have hc' : c x = b x := by
        unfold c
        change b x = v x at he'
        rw [← he',if_pos hb']
      rw [hs,hc']
      simp [b,i,j]
    · intro j' hj'
      rw [hs]
      simp [hj']
  · simp [hl]

lemma Acts.mem (h : Acts a T F) (hd : MeasurableSet D) (hf : BoundedField D F) :
    T ∈ TrueOrbitVNSet D hd := by
  apply Set.mem_centralizer_iff.mpr
  intro B hb
  have hq (s : Γ × K) : orbitQ D hd s * B = B * orbitQ D hd s :=
    Set.mem_centralizer_iff.mp hb _ ⟨fun _ => 1,measurable_const,1,by norm_num,
      fun _ => by simp,s,s,rfl⟩
  have hs (s : Γ × K) : star (orbitQ D hd s) = orbitQ D hd s := by
    unfold orbitQ
    rw [orbitMatrixUnit_star_weighted]
    simp only [star_one]
  apply orbitQ_jointly_separate D hd
  intro t
  change orbitQ D hd t * (B * T) = orbitQ D hd t * (T * B)
  apply star_injective
  apply orbitQ_jointly_separate D hd
  intro s
  have he : (orbitQ D hd t * (B * T)) * orbitQ D hd s =
      (orbitQ D hd t * (T * B)) * orbitQ D hd s := by
    have hc := Set.mem_centralizer_iff.mp hb _ (h.tensor_corner hd hf t s)
    calc
      _ = B * (orbitQ D hd t * T * orbitQ D hd s) := by rw [← mul_assoc,hq]; simp [mul_assoc]
      _ = _ := by rw [← hc]; simp only [mul_assoc,hq]
  have he' := congrArg star he
  change orbitQ D hd s * star (orbitQ D hd t * (B * T)) =
    orbitQ D hd s * star (orbitQ D hd t * (T * B))
  simp only [StarMul.star_mul,hs] at he' ⊢
  exact he'

lemma inner_sections (a : Fin k ≃ K) (u v : orbitHilbert (Γ := Γ × K) D) :
    ⟪u,v⟫_ℂ = ∫ y, ⟪slice (sections a u) y,slice (sections a v) y⟫_ℂ ∂bigBase D Γ K := by
  rw [← (sections a).inner_map_map u v,L2.inner_def,integral_prod _
    (L2.integrable_inner (𝕜 := ℂ) (sections a u) (sections a v))]
  apply integral_congr_ae
  filter_upwards [slice_eval (sections a u),slice_eval (sections a v)] with y hu hv
  have hm (f : I Γ k → ℂ) :
      (∫ i, f i ∂ampMeasure (Measure.count : Measure Γ) k) = ∫ i, f i ∂Measure.count := by
    rw [fiber_measure]
  rw [L2.inner_def,hm]
  exact integral_congr_ae (Eventually.of_forall fun i => by
    change ⟪sections a u (y,i),sections a v (y,i)⟫_ℂ = ⟪slice (sections a u) y i,slice (sections a v) y i⟫_ℂ
    rw [hu,hv])

lemma Acts.adjoint (h : Acts a T F) (hf : BoundedField D F) :
    Acts a (star T) (fun x => star (F x)) := by
  obtain ⟨A,hA⟩ := acts_exists a (field_star hf)
  have he : star T = A := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    change ⟪v,ContinuousLinearMap.adjoint T u⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,inner_sections a,inner_sections a v (A u)]
    apply integral_congr_ae
    filter_upwards [h v,hA u] with y hy hz
    rw [hy,hz]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  rwa [he]

lemma Acts.mul (h : Acts a T F) (g : Acts a R J) :
    Acts a (T * R) (fun x => F x * J x) := by
  intro u
  filter_upwards [h (R u),g u] with y hy hz
  change slice (sections a (T (R u))) y = F y.1 (J y.1 _)
  rw [hy,hz]

lemma Acts.add (h : Acts a T F) (g : Acts a R J) :
    Acts a (T + R) (fun x => F x + J x) := by
  intro u
  filter_upwards [h u,g u,slice_add (sections a (T u)) (sections a (R u))] with y hy hz hw
  change slice (sections a (T u + R u)) y = F y.1 (slice (sections a u) y) + J y.1 (slice (sections a u) y)
  rw [map_add,hw,hy,hz]

lemma Acts.poly (h : Acts a T F) (q : Polynomial ℝ) :
    Acts a (Polynomial.aeval T q) (fun x => Polynomial.aeval (F x) q) := by
  induction q using Polynomial.induction_on with
  | C c =>
    intro u
    simp only [Polynomial.aeval_C,ContinuousLinearMap.algebraMap_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul]
    exact slice_smul _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n c ih =>
    simp only [pow_succ,← mul_assoc]
    simp only [map_mul,Polynomial.aeval_X] at ih ⊢
    exact ih.mul h


lemma Acts.calculus (h : Acts a T F) (hf : BoundedField D F)
    (ht : IsSelfAdjoint T) (hs : ∀ x, IsSelfAdjoint (F x)) {g : ℝ → ℝ} (hg : Continuous g) :
    Acts a (cfc g T) (fun x => cfc g (F x)) := by
  unfold BoundedField at hf
  rw [onSet_eq] at hf
  obtain ⟨C,hC⟩ := hf.2
  let L := max C ‖T‖
  obtain ⟨q,hq⟩ := approximants L hg
  have lim {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
      (A : Y →L[ℂ] Y) (hA : IsSelfAdjoint A) (hb : ‖A‖ ≤ L) :
      Tendsto (fun n => Polynomial.aeval A (q n)) atTop (𝓝 (cfc g A)) := by
    have hsub : spectrum ℝ A ⊆ Icc (-L) L := by
      intro r hr
      have he := (spectrum.norm_le_norm_of_mem hr).trans hb
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using he)
    have he := tendsto_cfc_fun (hq.mono hsub)
      (Eventually.of_forall fun n => (q n).continuous.continuousOn)
    simp_rw [fun n => cfc_polynomial (q n) A hA] at he
    exact he
  intro u
  have he : Continuous (fun A : OrbitOp (Γ := Γ × K) D => sections a (A u)) :=
    (sections a).continuous.comp (continuous_id.clm_apply continuous_const)
  have hv : Tendsto (fun n => sections a (Polynomial.aeval T (q n) u)) atTop
      (𝓝 (sections a (cfc g T u))) :=
    (he.tendsto _).comp (lim T ht (le_max_right C ‖T‖))
  obtain ⟨φ,hφ,hv'⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hb : ∀ᵐ y ∂bigBase D Γ K, ‖F y.1‖ ≤ C := Measure.quasiMeasurePreserving_fst.ae hC
  filter_upwards [hb,slice_eval (sections a (cfc g T u)),sec_all hv',
    ae_all_iff.mpr (fun n => slice_eval (sections a ((Polynomial.aeval T (q n)) u))),
    ae_all_iff.mpr (fun n => h.poly (q n) u)] with y hy ha hl hh hh'
  apply fiber_ext
  intro i
  rw [ha]
  have hc : Continuous (fun B : FiberOp Γ k => B (slice (sections a u) y) i) := by
    have hm : Continuous (fun B : FiberOp Γ k => ⟪unitVec i,B (slice (sections a u) y)⟫_ℂ) :=
      continuous_const.inner (show Continuous (fun B : FiberOp Γ k =>
        B (slice (sections a u) y)) from continuous_id.clm_apply continuous_const)
    simpa only [unitVec_inner] using hm
  have hp : Tendsto (fun n => sections a (Polynomial.aeval T (q (φ n)) u) (y,i)) atTop
      (𝓝 (cfc g (F y.1) (slice (sections a u) y) i)) := by
    simp_rw [← hh,hh']
    exact (hc.tendsto _).comp ((lim _ (hs y.1) (hy.trans (le_max_left _ _))).comp
      hφ.tendsto_atTop)
  exact tendsto_nhds_unique (hl i) hp

lemma Acts.integrated (h : Acts a T F) (hd : MeasurableSet D)
    (hm : T ∈ TrueOrbitVNSet D hd) (hp : 0 ≤ T) :
    localizedTraceWeight D hd T = ∫⁻ x, traceFiber (F x) ∂onSet D := by
  rw [actual_integrated_diagonal_trace D hd T hm (actual_positive_quad T hp),onSet_eq]
  have he (t : Γ × K) : ∀ᵐ x ∂orbitDomainMeasure D,
      actualPositiveDiagonal D hd T t x =
        ENNReal.ofReal (entry (F x) ((rename a).symm t) ((rename a).symm t)).re := by
    let S (n : ℕ) : localizedE d := ⟨orbitExhaustionSet D n,
      orbitExhaustionSet_measurable D hd n,orbitExhaustionSet_finite D n⟩
    filter_upwards [ae_all_iff.mpr fun n => h.column hd (S n) t] with x hx
    have he (n : ℕ) : extractedLocalField D hd (S n).val (S n).property.1 (S n).property.2
        T t t x = if x.val ∈ (S n).val then
          entry (F x) ((rename a).symm t) ((rename a).symm t) else 0 := by
      simpa only [extractedLocalField,orbitSlice,eq_self_iff_true,and_true] using hx n t 1
    unfold actualPositiveDiagonal
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · rw [he n]
      split <;> simp
    · let n := spanningSetsIndex volume x.val
      have hn : x.val ∈ (S n).val := ⟨x.property,mem_spanningSetsIndex volume x.val⟩
      exact le_iSup_of_le n (by rw [he n,if_pos hn])
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with x hx
  unfold traceFiber
  rw [← (rename (Γ := Γ) a).symm.tsum_eq
    (fun i => ENNReal.ofReal (entry (F x) i i).re)]
  exact tsum_congr fun t => hx t

lemma Acts.moment (h : Acts a T F) (hd : MeasurableSet D) (hf : BoundedField D F)
    {p : ℝ} (hp : 0 < p) :
    actualTraceMoment D hd p T = ∫⁻ x, traceFiber (modulusPower (F x) p) ∂onSet D := by
  have hm := h.mem hd hf
  have hpow : Acts a (modulusPower T p) (fun x => modulusPower (F x) p) := by
    rw [DiscreteBridge.power_formula T hp]
    simp_rw [fun x => DiscreteBridge.power_formula (F x) hp]
    exact ((h.adjoint hf).mul h).calculus (field_mul (field_star hf) hf)
      (IsSelfAdjoint.star_mul_self T) (fun _ => IsSelfAdjoint.star_mul_self _)
      (Real.continuous_rpow_const (by positivity))
  have hm' : modulusPower T p ∈ TrueOrbitVNSet D hd := by
    rw [DiscreteBridge.power_formula T hp]
    exact tensor_cfc_mem_of_bicommutant _ _ (actual_bicomm_mul _
      (tensorVN_star_mem_general D hd T hm) hm) (IsSelfAdjoint.star_mul_self T) _
      (Real.continuous_rpow_const (by positivity))
  have he := hpow.integrated hd hm' CFC.rpow_nonneg
  rw [DiscreteBridge.power_formula T hp] at he
  exact he

lemma Acts.link {Q : PaperRealizationDomain Γ.subtype}
    {A : OrbitOp (Γ := Γ × K) Q.D} {B : Q.D → FiberOp Γ k}
    [SigmaFinite (orbitDomainMeasure Q.D)] (h : Acts a A B)
    (u : AmpPhysicalHaar Γ.subtype K)
    (hu : ∀ᵐ x ∂orbitDomainMeasure Q.D, ∀ i j : I Γ k,
      entry (B x) i j = coeff u x.val (rename a i) (rename a j)) : Linked Q u A := by
  intro S s
  apply lift_all
  filter_upwards [h.column Q.hD S s,hu] with x hx he
  intro t r
  rw [hx,he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  by_cases hh : x.val ∈ S.val ∧ r = 1 <;> simp [hh]

end KernelIdentification


/- The unbounded case of the p-moment is handled by Linked.gauge. -/

end PalomarR407
