module

public import Solution.KernelOne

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
open R407 Set ModelBridge PlancherelBridge
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 460000

local instance kernelSLBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩
variable {Γ : Subgroup (SL d)} [DiscreteTopology Γ] [Countable Γ]
  {K : Type} [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]
  {D : Set (V d)} {k : ℕ}

/-- The discrete orbit construction is measured with the actual given countable
group sigma algebra, identified with the full sigma algebra, not a changed measure. -/
private theorem fixed_domain_equiv {T : Type} [Group T] [Countable T]
    [m : MeasurableSpace T] [MeasurableSingletonClass T]
    (ρ : T →* SL d) (D : Set (RealMat d)) (hD : MeasurableSet D)
    (hDX : D ⊆ nonsingular d)
    (hu : ∀ x ∈ nonsingular d, ∃! z : D × T, orbitMap ρ D z = x)
    (hd : ∀ h : RealMat d → ℝ≥0∞, Measurable h →
      (∫⁻ x,h x ∂volume) = ∫⁻ x in D, ∑' g : T, h (matrixAction ρ g x) ∂volume) :
    ∃ e : D × T ≃ᵐ nonsingular d,
      (∀ x g, (e (x,g)).val = matrixAction ρ g x.val) ∧
      MeasurePreserving e ((orbitDomainMeasure D).prod (Measure.count : Measure T))
        (orbitDomainMeasure (nonsingular d)) := by
  have hm : m = ⊤ := top_unique (fun s _ => (Set.to_countable s).measurableSet)
  subst m
  exact ⟨orbitMeasEquiv ρ D hD hDX hu, fun _ _ => rfl,
    orbitMeasEquiv_preserving ρ D hD hDX hu hd⟩

lemma domain (Q : PaperRealizationDomain Γ.subtype) : Domain Γ Q.D := by
  let ρ := dualRep Γ.subtype
  have hu : ∀ x ∈ nonsingular d, ∃! z : Q.D × Γ, orbitMap ρ Q.D z = x := by
    intro x hx
    have he : orbitMap ρ Q.D = fun z => realDualAct Γ.subtype z.2 z.1.val :=
      funext fun z => dualRep_act_eq Γ.subtype z.2 z.1.val
    rw [he]
    exact Q.hU x hx
  have hdis : ∀ h : RealMat d → ℝ≥0∞, Measurable h →
      ∫⁻ x, h x ∂volume = ∫⁻ x in Q.D, ∑' g : Γ, h (matrixAction ρ g x) ∂volume := by
    intro h hm
    unfold ρ
    simp_rw [dualRep_act_eq]
    exact Q.hdis h hm
  obtain ⟨e,he,hp⟩ := fixed_domain_equiv ρ Q.D Q.hD Q.hDX hu hdis
  refine ⟨Q.hD,Q.hDX,by rw [dx_eq]; exact Q.hpos,?_,e,?_,?_⟩
  · rw [onSet_eq]
    exact orbitDomain_sigmaFinite Q.D Q.hD
  · exact fun x g => (he x g).trans (dualRep_act_eq Γ.subtype g x.val)
  · rw [onSet_eq,onSet_eq]
    exact hp

local instance countLocal : IsLocallyFiniteMeasure (Measure.count : Measure Γ) :=
  ⟨fun x => ⟨{x},(isOpen_discrete _).mem_nhds (mem_singleton_self x),by simp⟩⟩

@[reducible] local instance kernelMatrixMeasure (n : ℕ) : MeasureSpace (V n) :=
  (MeasureSpace.pi : MeasureSpace (Fin n → Fin n → ℝ))
local instance kernelMatrixFiniteCompacts (n : ℕ) : IsFiniteMeasureOnCompacts (volume : Measure (V n)) :=
  (show IsFiniteMeasureOnCompacts (volume : Measure (RealMat n)) from inferInstance)
local instance kernelMatrixSigma (n : ℕ) : SigmaFinite (volume : Measure (V n)) :=
  (show SigmaFinite (volume : Measure (RealMat n)) from inferInstance)
local instance haarLocal : IsLocallyFiniteMeasure (haar Γ) := by
  unfold haar
  rw [dx_eq]
  exact (inferInstance : IsLocallyFiniteMeasure ((volume : Measure (RealMat d)).prod (Measure.count : Measure Γ)))

local instance haarSigma : SigmaFinite (haar Γ) := by
  unfold haar
  rw [dx_eq]
  exact (inferInstance : SigmaFinite ((volume : Measure (RealMat d)).prod (Measure.count : Measure Γ)))

def four (f : Kernels (G Γ) k) (x : V d) (t s : I Γ k) : ℂ :=
  ∫ v, character v (beta t.1 x) * f t.2 s.2 (v,t.1*s.1⁻¹) ∂dx d

def Good (f : Kernels (G Γ) k) := ∀ i j, Continuous (f i j) ∧ HasCompactSupport (f i j)

variable {f : Kernels (G Γ) k}

lemma Good.integrable (h : Good f) (i j : Fin k) (g : Γ) :
    Integrable (fun v => f i j (v,g)) (volume : Measure (RealMat d)) := by
  have hc : Continuous (fun v : RealMat d => f i j (v,g)) :=
    (h i j).1.comp (continuous_id.prodMk continuous_const)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact ((h i j).2.isCompact.image continuous_fst)
  intro x hx
  exact ⟨(x,g),subset_tsupport (f i j) hx,rfl⟩

lemma Good.physical (h : Good f) (a : Fin k ≃ K) :
    ∃ u : AmpPhysicalHaar Γ.subtype K, GraphKernels.Rep Γ.subtype a u f := by
  have hm (i j : Fin k) : MemLp (f i j) 2
      ((volume : Measure (RealMat d)).prod (Measure.count : Measure Γ)) :=
    (h i j).1.memLp_of_hasCompactSupport (h i j).2
  let v (i j : Fin k) := (hm i j).toLp (f i j)
  refine ⟨fun i j => (actualHaarToProduct Γ.subtype).symm (v (a.symm i) (a.symm j)),?_⟩
  intro i j
  change ((actualHaarToProduct Γ.subtype) ((actualHaarToProduct Γ.subtype).symm
    (v (a.symm (a i)) (a.symm (a j)))) : G Γ → ℂ) =ᵐ[_] f i j
  rw [a.symm_apply_apply,a.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  exact (hm i j).coeFn_toLp

lemma Good.coeff (h : Good f) (Q : PaperRealizationDomain Γ.subtype)
    {u : AmpPhysicalHaar Γ.subtype K} {a : Fin k ≃ K} (hu : GraphKernels.Rep Γ.subtype a u f) :
    ∀ᵐ x ∂orbitDomainMeasure Q.D, ∀ t s : I Γ k,
      four f x.val t s = KernelIdentification.coeff u x.val (rename a t) (rename a s) := by
  refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun s => ?_
  let g := t.1 * s.1⁻¹
  let v := actualHaarToProduct Γ.subtype (u (a t.2) (a s.2))
  have he : (fiberLp volume v g : V d → ℂ) =ᵐ[(volume : Measure (RealMat d))]
      (fun x => f t.2 s.2 (x,g)) := by
    refine (fiberLp_ae volume v g).trans ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (hu t.2 s.2)] with x hx
    exact Measure.ae_count_iff.mp hx g
  have hx := CoordinateBridge.matrix_integral_formula _ _ (h.integrable t.2 s.2 g) he
  have ht := (betaAct_measurePreserving (Γ.subtype t.1)).quasiMeasurePreserving.ae hx
  exact (orbitDomain_subtype_preserving Q.D Q.hD).quasiMeasurePreserving.ae
    (ae_mono Measure.restrict_le_self (ht.mono fun _ hz => hz.symm))

/-- One group displacement and one ordered pair of matrix indices. The
    row mask leaves exactly one entry of the permutation in that row. -/
lemma band (f : Kernels (G Γ) k) (g : Γ) (i j : Fin k) (D : Set (V d)) :
    ∃ (B : D → FiberOp Γ k) (C : ℝ), (∀ x, ‖B x‖ ≤ C) ∧
      ∀ x t s, entry (B x) t s =
        if i = t.2 ∧ j = s.2 ∧ g = t.1*s.1⁻¹ then four f x.val t s else 0 := by
  let C := ∫ v, ‖f i j (v,g)‖ ∂dx d
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  let e : I Γ k ≃ I Γ k := Equiv.prodCongr (Equiv.mulLeft g⁻¹) (Equiv.swap i j)
  have he : MeasurePreserving e (ampMeasure (Measure.count : Measure Γ) k)
      (ampMeasure (Measure.count : Measure Γ) k) := by rw [fiber_measure]; exact count_perm e
  let U : E Γ k →ₗᵢ[ℂ] E Γ k := Lp.compMeasurePreservingₗᵢ ℂ e he
  let b (x : D) (t : I Γ k) := if i = t.2 then
    ∫ v, character v (beta t.1 x.val) * f i j (v,g) ∂dx d else 0
  have hb (x : D) (t : I Γ k) : ‖b x t‖ ≤ C := by
    unfold b
    split
    · apply (norm_integral_le_integral_norm _).trans_eq
      apply integral_congr_ae
      exact Eventually.of_forall fun v => by
        change ‖character v (beta t.1 x.val) * f i j (v,g)‖ = ‖f i j (v,g)‖
        rw [norm_mul,scalar_transform,matChar_norm,one_mul]
    · rwa [norm_zero]
  let B (x : D) : FiberOp Γ k :=
    (boundedMulOp (b x) (measurable_of_countable _) (hb x)).comp U.toContinuousLinearMap
  refine ⟨B,C,?_,?_⟩
  · intro x
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    exact (boundedMul_norm (b x) (measurable_of_countable _) (hb x) (U v)).trans_eq
      (by rw [U.norm_map])
  · intro x t s
    have hu : U (unitVec s) t = unitVec s (e t) :=
      TraceBridge.amp_count_ae (P := fun z => U (unitVec s) z = unitVec s (e z))
        (Lp.coeFn_compMeasurePreserving (unitVec s) he) t
    have ha : entry (B x) t s = b x t * U (unitVec s) t :=
      TraceBridge.amp_count_ae (P := fun z => entry (B x) z s = b x z * U (unitVec s) z)
        (boundedMulOp_ae (b x) (measurable_of_countable _) (hb x) (U (unitVec s))) t
    rw [ha,hu,vec_apply]
    by_cases hi : i = t.2
    · have heq : e t = s ↔ j = s.2 ∧ g = t.1*s.1⁻¹ := by
        change (g⁻¹*t.1,Equiv.swap i j t.2) = s ↔ _
        rw [Prod.ext_iff]
        simp only [← hi,Equiv.swap_apply_left]
        constructor
        · rintro ⟨h₁,h₂⟩
          exact ⟨h₂,by rw [← h₁]; group⟩
        · rintro ⟨h₂,h₁⟩
          exact ⟨by rw [h₁]; group,h₂⟩
      by_cases hj : j = s.2
      · by_cases hg : g = t.1*s.1⁻¹
        · have ht := heq.mpr ⟨hj,hg⟩
          simp [b,hi,hj,hg,ht,four]
        · have ht : e t ≠ s := fun h => hg (heq.mp h).2
          simp [hg,ht]
      · have ht : e t ≠ s := fun h => hj (heq.mp h).1
        simp [hj,ht]
    · simp [b,hi]

lemma entry_sum {J : Type} (S : Finset J) (A : J → FiberOp Γ k) (t s : I Γ k) :
    entry (∑ i ∈ S, A i) t s = ∑ i ∈ S, entry (A i) t s := by
  simp only [entry,← inner_unit _ t,_root_.sum_apply,inner_sum]

lemma Good.field (h : Good f) (Q : PaperRealizationDomain Γ.subtype)
    {u : AmpPhysicalHaar Γ.subtype K} {a : Fin k ≃ K} (hu : GraphKernels.Rep Γ.subtype a u f) :
    ∃ B : Q.D → FiberOp Γ k, BoundedField Q.D B ∧
      ∀ x t s, entry (B x) t s = four f x.val t s := by
  let L (i j : Fin k) : Finset Γ := ((h i j).2.isCompact.image continuous_snd).finite_of_discrete.toFinset
  choose B C hb he using fun (i j : Fin k) (g : Γ) => band f g i j Q.D
  let F (x : Q.D) := ∑ i : Fin k, ∑ j : Fin k, ∑ g ∈ L i j, B i j g x
  have hf (x : Q.D) (t s : I Γ k) : entry (F x) t s = four f x.val t s := by
    let g := t.1*s.1⁻¹
    unfold F
    simp only [entry_sum,he]
    rw [Finset.sum_eq_single_of_mem t.2 (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem s.2 (Finset.mem_univ _)]
      · by_cases hm : g ∈ L t.2 s.2
        · rw [Finset.sum_eq_single_of_mem g hm]
          · simp [g]
          · intro z _ hz
            simp [show z ≠ t.1*s.1⁻¹ from hz]
        · have hz (v : V d) : f t.2 s.2 (v,g) = 0 := by
            by_contra hn
            apply hm
            change g ∈ ((h t.2 s.2).2.isCompact.image continuous_snd).finite_of_discrete.toFinset
            exact ((h t.2 s.2).2.isCompact.image continuous_snd).finite_of_discrete.mem_toFinset.mpr
              ⟨(v,g),subset_tsupport (f t.2 s.2) hn,rfl⟩
          have hzero : four f x.val t s = 0 := by
            unfold four
            change (∫ v, character v (beta t.1 x.val) * f t.2 s.2 (v,g) ∂dx d) = 0
            simp [hz]
          simp [hzero]
      · intro j _ hj
        simp [hj]
    · intro i _ hi
      simp [hi]
  refine ⟨F,⟨?_,∑ i : Fin k, ∑ j : Fin k, ∑ g ∈ L i j, C i j g,?_⟩,hf⟩
  · intro t s
    rw [onSet_eq]
    refine ((coeff_meas u (rename a t) (rename a s)).comp
      measurable_subtype_coe).aemeasurable.congr ?_
    filter_upwards [h.coeff Q hu] with x hx
    exact (hx t s).symm.trans (hf x t s).symm
  · filter_upwards with x
    unfold F
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => hb i j g x)


lemma Good.columns (h : Good f) {U : OrbitUnitary Γ D k} (hU : FourierCoordinates U)
    {B : D → FiberOp Γ k} (he : ∀ x t s, entry (B x) t s = four f x.val t s)
    [SigmaFinite (onSet D)] : ColumnTransform U f B := by
  have hm (i j : Fin k) : MemLp (f i j) 2 (haar Γ) :=
    (h i j).1.memLp_of_hasCompactSupport (h i j).2
  obtain ⟨v,hv⟩ := ConvolutionTransport.assemble_columns hm
  intro j
  have hc : Continuous (physicalColumn f j) :=
    continuous_prod_of_discrete_right.mpr fun i => (h i j).1
  have hs : HasCompactSupport (physicalColumn f j) := by
    have hK : IsCompact (⋃ i : Fin k, tsupport (f i j)) :=
      isCompact_iUnion fun i => (h i j).2.isCompact
    apply HasCompactSupport.of_support_subset_isCompact
      (hK.prod (isCompact_univ : IsCompact (univ : Set (Fin k))))
    rintro ⟨x,i⟩ hx
    exact ⟨mem_iUnion.mpr ⟨i,subset_tsupport (f i j) hx⟩,mem_univ _⟩
  refine ⟨v j,hv j,?_⟩
  filter_upwards [hU (v j) (physicalColumn f j) hc hs (hv j)] with z hz
  rw [hz,spectralColumn,he]
  simp only [physicalColumn,four,inv_inv]

theorem gauge_eq_kernelNorm (Q : PaperRealizationDomain Γ.subtype)
    (a : Fin k ≃ K) (hk : 1 ≤ k) (p : ℝ) [Fact (1 ≤ p)] (h : Good f) :
    GraphKernels.gauge Γ.subtype a Q.D Q.hD Q.hdis Q.e Q.he p f =
      kernelNorm (ambient Γ) p f := by
  have hd := domain Q
  letI : SigmaFinite (onSet Q.D) := hd.2.2.2.1
  letI : SigmaFinite (orbitDomainMeasure Q.D) := orbitDomain_sigmaFinite Q.D Q.hD
  obtain ⟨u,hu⟩ := h.physical a
  obtain ⟨B,hB,hb⟩ := h.field Q hu
  obtain ⟨T,hT⟩ := acts_exists a hB
  have hlink : Linked Q u T := Acts.link (Q := Q) hT u (by
    filter_upwards [h.coeff Q hu] with x hx
    exact fun i j => (hb x i j).trans (hx i j))
  obtain ⟨U,hU⟩ := fourier_coordinates_exists (inferInstance : DiscreteTopology Γ) hd k hk
  obtain ⟨A,_,ha⟩ := ModelBridge.realize_vn hd hU hB
  have hc := h.columns hU hb
  have hconv := ((ConvolutionTransport.convolution_iff_columns hd hU ha f).mpr hc).2
  have h2 : actualTraceMoment Q.D Q.hD 2 T ≠ ⊤ := by
    rw [actualMoment_two,((hT.adjoint hB).mul hT).integrated Q.hD
      (actual_bicomm_mul _ (tensorVN_star_mem_general _ _ _ (hT.mem Q.hD hB)) (hT.mem Q.hD hB))
      (star_mul_self_nonneg T),trace_integral_square]
    exact (hc.finite hB).ne
  have hp : 1 ≤ p := Fact.out
  rw [hlink.gauge p (hT.mem Q.hD hB) h2 a hu,
    hT.moment Q.hD hB (zero_lt_one.trans_le hp),kernelNorm_eq hconv p,
    ConvolutionTransport.norm_eq hd hU ha hB p hp] <;> rfl

end KernelIdentification

namespace GraphKernels
open R407
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
local instance kernelSLBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩
local instance kernelMeas (k : ℕ) : MeasurableSpace (AmpCyclic k) := ⊤
local instance kernelSingleton (k : ℕ) : MeasurableSingletonClass (AmpCyclic k) := ⟨fun _ => trivial⟩
local instance kernelTop (k : ℕ) : TopologicalSpace (AmpCyclic k) := ⊥
local instance kernelDiscrete (k : ℕ) : DiscreteTopology (AmpCyclic k) := ⟨rfl⟩
local instance kernelBorel (k : ℕ) : BorelSpace (AmpCyclic k) := ⟨borel_eq_top_of_discrete.symm⟩

variable {Γ : Subgroup (SL d)} [DiscreteTopology Γ] [Countable Γ]
  (Q : PaperRealizationDomain Γ.subtype) (p : ℝ) [Fact (1 ≤ p)]

/-- Exact equality in the extended nonnegative reals for every compact continuous
    matrix kernel. No prior membership in either Lᵖ domain is required. -/
theorem level_eq_kernelNorm {k : ℕ} [NeZero k] (f : Kernels (G Γ) k)
    (hf : ∀ i j, Continuous (f i j) ∧ HasCompactSupport (f i j)) :
    level Γ.subtype Q p f = kernelNorm (ambient Γ) p f :=
  KernelIdentification.gauge_eq_kernelNorm Q (ampCyclicEquiv (l := k))
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) p hf

theorem tests_iff_fourier (M : G Γ → ℂ) (hM : Continuous M) (B : ℝ) :
    Tests Γ.subtype Q p M B ↔
      ∀ (k : ℕ) [NeZero k], fourier (ambient Γ) p M k ≤ ENNReal.ofReal B := by
  unfold Tests
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  letI := hk
  rw [BudgetBridge.fourier_cap (ambient Γ) p M k ENNReal.ofReal_lt_top]
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  have hmf (i j : Fin k) : Continuous (fun x => M x * f i j x) ∧
      HasCompactSupport (fun x => M x * f i j x) := by
    refine ⟨hM.mul (hf i j).1,?_⟩
    apply HasCompactSupport.of_support_subset_isCompact (hf i j).2.isCompact
    intro x hx
    exact subset_tsupport (f i j) (fun he => hx (by simp [he]))
  have he₁ := level_eq_kernelNorm Q p f hf
  have he₂ := level_eq_kernelNorm Q p (fun (i j : Fin k) (x : G Γ) => M x * f i j x) hmf
  change (_ → level Γ.subtype Q p (fun (i j : Fin k) (x : G Γ) => M x * f i j x) ≤ _)
    ↔ (_ → _)
  rw [he₁,he₂]

end GraphKernels


section PhaseFailure

attribute [local instance] slBorelTwo freeDisc freeCount
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 400000

/-- Corollary 1.2. The explicit free pair gives a closed discrete copy in the
unimodular Lie group and one continuous symbol violating restriction for every p ≠ 2. -/
theorem failure :
    Function.Bijective evaluateWord.rangeRestrict ∧
    IsClosed (FreeSub : Set (SL 2)) ∧ LieAndUnimodular FreeSub ∧
    IsClosed (Set.range embedded) ∧ DiscreteTopology (Set.range embedded) ∧
    Function.Injective embedded ∧ (∀ s t, embedded (s * t) = mulG (embedded s) (embedded t)) ∧
    Symbol phase ∧ ∀ p : ℝ, 1 < p → p ≠ 2 →
      fourierCB (ambient FreeSub) p phase < ⊤ ∧
      fourier (discrete FreeSub) p (restrictSymbol phase) 1 = ⊤ := by
  obtain ⟨heval, hclosed, hlie, hrange, hdisc, hinj, hmul, hsym⟩ := free_geometry
  refine ⟨heval, hclosed, hlie, hrange, hdisc, hinj, hmul, hsym, ?_⟩
  intro p hp hp2
  refine ⟨?_, phase_discrete_unbounded p hp hp2⟩
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨Q, _⟩ := BudgetBridge.orbit_quotient (d := 2) le_rfl FreeSub p hp
  obtain ⟨B, hB, hcb⟩ := BudgetBridge.orbit_phase p hp Q
  have ht := GraphKernels.tests_of_cb FreeSub.subtype Q p hcb
  -- The constant extension of the restricted phase is definitionally the same phase.
  change GraphKernels.Tests FreeSub.subtype Q p phase B at ht
  have hall := (GraphKernels.tests_iff_fourier Q p phase hsym.1 B).mp ht
  have hsup : fourierCB (ambient FreeSub) p phase ≤ ENNReal.ofReal B := by
    unfold fourierCB
    exact iSup_le fun k : ℕ => hall (k + 1)
  exact hsup.trans_lt ENNReal.ofReal_lt_top

end PhaseFailure


namespace ExactRealization
open R407 BudgetBridge

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 460000

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩
local instance cyclicMeas (k : ℕ) : MeasurableSpace (AmpCyclic k) := ⊤
local instance cyclicSingleton (k : ℕ) : MeasurableSingletonClass (AmpCyclic k) :=
  ⟨fun _ => trivial⟩
local instance cyclicTop (k : ℕ) : TopologicalSpace (AmpCyclic k) := ⊥
local instance cyclicDiscrete (k : ℕ) : DiscreteTopology (AmpCyclic k) := ⟨rfl⟩
local instance cyclicBorel (k : ℕ) : BorelSpace (AmpCyclic k) :=
  ⟨borel_eq_top_of_discrete.symm⟩

variable {Γ : Subgroup (SL d)}

/-- Testing at all finite nonnegative real bounds determines the extended order,
including when the right hand side is infinite. -/
lemma compare_finite_caps {a b : ℝ≥0∞}
    (h : ∀ B : ℝ, 0 ≤ B → b ≤ ENNReal.ofReal B → a ≤ ENNReal.ofReal B) : a ≤ b := by
  by_cases hb : b = ⊤
  · rw [hb]
    exact le_top
  · have he := ENNReal.ofReal_toReal hb
    exact (h b.toReal ENNReal.toReal_nonneg he.symm.le).trans_eq he

/-- At a fixed matrix size, arbitrary product labels and rectangular corners
give precisely the same bound. Both embeddings preserve the first label, and
zero extension preserves the unnormalized Schatten norm. -/
lemma product_cap (m : Γ → ℂ) (k : ℕ) [NeZero k] {p B : ℝ}
    (hp : 0 < p) (hB : 0 ≤ B) :
    schur p m k ≤ ENNReal.ofReal B ↔
      finiteLabelSchurBound (fun z : Γ × AmpCyclic k => m z.1) p B := by
  classical
  rw [schur_cap p m k hB]
  let a := ampCyclicEquiv (l := k)
  constructor
  · intro h F A
    let L := F.image Prod.fst
    let j : F ↪ L × Fin k :=
      { toFun := fun i =>
          (⟨i.val.1,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩,a.symm i.val.2)
        inj' := by
          intro i t he
          apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst he))
            (a.symm.injective (congrArg Prod.snd he)) }
    have he : action m L (matrixZeroExtend j A) =
        matrixZeroExtend j (finiteLabelSchur (fun z : Γ × AmpCyclic k => m z.1) F A) := by
      apply schur_zero_extend
      intro i t
      rfl
    have hb := h L (matrixZeroExtend j A)
    rw [he] at hb
    simp only [finiteSchatten_decEq_canonical] at hb ⊢
    rw [finiteSchatten_zero_extend j _ hp,finiteSchatten_zero_extend j _ hp] at hb
    exact hb
  · intro h F A
    let e : F × Fin k ↪ Γ × AmpCyclic k :=
      (Function.Embedding.subtype (fun g => g ∈ F)).prodMap a.toEmbedding
    let L := Finset.univ.map e
    let j : F × Fin k ↪ L :=
      { toFun := fun i => ⟨e i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
        inj' := fun _ _ hij => e.injective (congrArg Subtype.val hij) }
    have he : finiteLabelSchur (fun z : Γ × AmpCyclic k => m z.1) L (matrixZeroExtend j A) =
        matrixZeroExtend j (action m F A) := by
      apply schur_zero_extend
      intro i t
      rfl
    have hb := h L (matrixZeroExtend j A)
    rw [he] at hb
    simp only [finiteSchatten_decEq_canonical] at hb ⊢
    rw [finiteSchatten_zero_extend j _ hp,finiteSchatten_zero_extend j _ hp] at hb
    exact hb

variable [DiscreteTopology Γ] [Countable Γ]
  (Q : PaperRealizationDomain Γ.subtype) (p : ℝ) [Fact (1 ≤ p)]

/-- At a single positive matrix size the compact kernel inequality is equivalent
to a bounded extension on the trace completion. The two compact kernels need
not have finite norm before the inequality is tested. -/
lemma level_cap (k : ℕ) [NeZero k] (M : G Γ → ℂ) (hM : Continuous M)
    {C B : ℝ} (hC : ∀ x, ‖M x‖ ≤ C) (hB : 0 ≤ B) :
    fourier (ambient Γ) p M k ≤ ENNReal.ofReal B ↔
      ∃ T : ActualTraceLpCompletion (Γ := Γ × AmpCyclic k) Q.D Q.hD p →L[ℂ]
          ActualTraceLpCompletion (Γ := Γ × AmpCyclic k) Q.D Q.hD p,
        ‖T‖ ≤ B ∧ IsAmpActualFourierExtension (K := AmpCyclic k) Q.D Q.hD Γ.subtype
          Q.hdis Q.e Q.he p M hM.measurable hC T := by
  rw [fourier_cap (ambient Γ) p M k ENNReal.ofReal_lt_top,
    ← GraphKernels.test_iff Γ.subtype (ampCyclicEquiv (l := k)) M hM.measurable hC
      Q.D Q.hD Q.hDX Q.hU Q.hdis Q.e Q.he p B hB]
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  have hout (i j : Fin k) : Continuous (fun x => M x * f i j x) ∧
      HasCompactSupport (fun x => M x * f i j x) := by
    refine ⟨hM.mul (hf i j).1,?_⟩
    apply HasCompactSupport.of_support_subset_isCompact (hf i j).2.isCompact
    intro x hx
    exact subset_tsupport (f i j) (fun he => hx (by simp [he]))
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have he₁ := KernelIdentification.gauge_eq_kernelNorm (f := f) Q (ampCyclicEquiv (l := k)) hk p hf
  have he₂ := KernelIdentification.gauge_eq_kernelNorm (f := fun (i j : Fin k) (x : G Γ) => M x * f i j x)
      Q (ampCyclicEquiv (l := k)) hk p hout
  change (_ → _) ↔ (_ → GraphKernels.gauge Γ.subtype (ampCyclicEquiv (l := k))
    Q.D Q.hD Q.hdis Q.e Q.he p (fun (i j : Fin k) (x : G Γ) => M x * f i j x) ≤ _)
  rw [he₁,he₂]

include Q

/-- Restriction at the origin contracts the norm at each fixed amplification.
The dilation argument uses the homogeneous realization domain. -/
lemma restriction (k : ℕ) [NeZero k] (M : G Γ → ℂ) (hM : Symbol M) :
    schur p (restrictSymbol M) k ≤ fourier (ambient Γ) p M k := by
  obtain ⟨hc,C,hC⟩ := hM
  have hp : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (0,1))
  apply compare_finite_caps
  intro B hB h
  apply (product_cap _ k hp hB).mpr
  obtain ⟨T,hb,hT⟩ := (level_cap Q p k M hc hC hB).mp h
  have hs := amp_actual_restriction_finiteLabelSchurBound Q.D Q.hD Γ.subtype
    Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom M hc.measurable
    (fun g => hc.comp (by fun_prop : Continuous (fun x : V d => (x,g)))) hC₀ hC T hT
  intro F A
  exact (hs F A).trans (mul_le_mul_of_nonneg_right hb
    (@finiteSchatten_nonneg F _ (schurLabelsDecEq F) p A))

/-- The constant extension attains the Schur norm at each positive matrix size.
The proof at level one uses only the ordinary bound, even if the sequence
of amplified bounds is unbounded. -/
lemma constant_level (k : ℕ) [NeZero k] (m : Γ → ℂ) (hm : Symbol (extend m)) :
    fourier (ambient Γ) p (extend m) k = schur p m k := by
  have hlow : schur p m k ≤ fourier (ambient Γ) p (extend m) k := restriction Q p k (extend m) hm
  refine le_antisymm ?_ hlow
  obtain ⟨hc,C,hC⟩ := hm
  have hb : ∀ g : Γ, ‖m g‖ ≤ C := fun g => hC (0,g)
  have hp : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  apply compare_finite_caps
  intro B hB h
  have hlabel := (product_cap m k hp hB).mp h
  let w := fun z : Γ × AmpCyclic k => m z.1
  apply (level_cap Q p k (extend m) hc hC hB).mpr
  refine ⟨actualAmbientSchur Q.D Q.hD p w hlabel,?_,
    amp_constant_actualFourierExtension Q.D Q.hD Γ.subtype Q.hdis Q.e Q.he p m hb hlabel⟩
  obtain ⟨E,hE,hE₀,hEf⟩ := positive_orbitDomain_cell Q.D Q.hD Q.hpos
  rw [actualAmbientSchur_norm_eq Q.D Q.hD p w hlabel E hE hE₀ hEf]
  exact completedSchur_norm_le w p hB hlabel

/-- The completely bounded restriction estimate follows by taking the supremum
over the positive matrix sizes. -/
lemma restriction_cb (M : G Γ → ℂ) (hM : Symbol M) :
    schurCB p (restrictSymbol M) ≤ fourierCB (ambient Γ) p M := by
  unfold schurCB fourierCB
  exact iSup_mono (fun k => restriction Q p (k+1) M hM)

/-- Supremizing the level identities in the extended order also covers the case
where neither side is finite. -/
lemma constant_cb (m : Γ → ℂ) (hm : Symbol (extend m)) :
    fourierCB (ambient Γ) p (extend m) = schurCB p m := by
  unfold fourierCB schurCB
  exact iSup_congr (fun k => constant_level Q p (k+1) m hm)

end ExactRealization


end PalomarR407
