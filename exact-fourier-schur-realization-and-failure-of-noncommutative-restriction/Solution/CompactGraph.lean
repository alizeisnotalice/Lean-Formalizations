module

public import Solution.ScalarGraphBand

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

namespace CompactCore
open R407 Set OrbitBand GraphBudget
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 400000

variable {Γ K : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
  [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]
  (ρ : Γ →* SL d) (D : Set (RealMat d)) (hD : MeasurableSet D)
  (hDX : D ⊆ nonsingular d)
  (hU : ∀ x ∈ nonsingular d, ∃! z : D × Γ, realDualAct ρ z.2 z.1.val = x)
  (hdis : ∀ h : RealMat d → ℝ≥0∞, Measurable h →
    ∫⁻ ξ, h ξ ∂volume = ∫⁻ x in D, ∑' g : Γ, h (realDualAct ρ g x) ∂volume)
  (e : D × Γ ≃ᵐ nonsingular d) (he : ∀ z : D × Γ, (e z).val = realDualAct ρ z.2 z.1.val)
  (p : ℝ) [Fact (1 ≤ p)]

def line (γ : Γ) : Band Γ Γ :=
  ⟨Function.Embedding.refl Γ,(Equiv.mulLeft γ⁻¹).toEmbedding⟩

def place (γ : Γ) (u : MatL2 d) : HaarHilbert (actualHaar ρ) :=
  (actualHaarToProduct ρ).symm (assembleCountEquiv volume (_root_.lp.single 2 γ u))

lemma place_cont (γ : Γ) : Continuous (place ρ γ) :=
  (actualHaarToProduct ρ).symm.continuous.comp
    ((assembleCountEquiv (I := Γ) (volume : Measure (RealMat d))).continuous.comp
      (_root_.lp.isometry_single (E := fun _ : Γ => MatL2 d) (p := 2) γ).continuous)

lemma place_compact (γ : Γ) (u : MatL2 d)
    (hu : ∃ f : RealMat d → ℂ, Continuous f ∧ HasCompactSupport f ∧
      (u : RealMat d → ℂ) =ᵐ[volume] f) : place ρ γ u ∈ compactHaar ρ := by
  obtain ⟨f,hf,hc,ha⟩ := hu
  let a (z : RealMat d × Γ) := if z.2 = γ then f z.1 else 0
  have hcont : Continuous a := by
    apply continuous_prod_of_discrete_right.mpr
    intro t
    by_cases ht : t = γ
    · simpa [a,ht] using hf
    · simpa [a,ht] using (continuous_const : Continuous fun _ : RealMat d => (0 : ℂ))
  refine ⟨a,hcont,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (IsCompact.prod (show IsCompact (tsupport f) from hc) (isCompact_singleton (x := γ)))
    rintro ⟨x,t⟩ h
    by_cases ht : t = γ
    · refine ⟨subset_tsupport f ?_,ht⟩
      intro hx
      exact h (by simp [a,ht,hx])
    · exact False.elim (h (by simp [a,ht]))
  · rw [place,LinearIsometryEquiv.apply_symm_apply]
    let v : FiberFamily (I := Γ) (volume : Measure (RealMat d)) := _root_.lp.single 2 γ u
    refine (assembleCountL2_ae volume v).trans ?_
    apply (counted_ae_eq volume (familyFun_measurable volume _) hcont.measurable).mpr
    intro t
    change (v t : RealMat d → ℂ) =ᵐ[volume] (fun x => if t = γ then f x else 0)
    by_cases ht : t = γ
    · subst t
      simp only [v,_root_.lp.single_apply_self,if_true]
      exact ha
    · unfold v
      rw [_root_.lp.single_apply_ne _ _ _ ht]
      simp only [if_neg ht]
      exact Lp.coeFn_zero ℂ 2 _

lemma place_coeff (γ : Γ) (u : MatL2 d) (t : Γ) :
    partialCoefficients d (actualHaarToProduct ρ (place ρ γ u)) t =
    if t = γ then matFourierL2 d u else 0 := by
  let v : FiberFamily (I := Γ) (volume : Measure (RealMat d)) := _root_.lp.single 2 γ u
  have h : fiberFamily volume (actualHaarToProduct ρ (place ρ γ u)) = v := by
    apply (assembleCountEquiv (I := Γ) (volume : Measure (RealMat d))).injective
    rw [assemble_fiberFamily,place,LinearIsometryEquiv.apply_symm_apply]
  have ht := congrArg (fun w : FiberFamily (I := Γ) (volume : Measure (RealMat d)) => w t) h
  change fiberLp volume (actualHaarToProduct ρ (place ρ γ u)) t = v t at ht
  unfold partialCoefficients
  rw [ht]
  by_cases heq : t = γ
  · subst t
    rw [if_pos rfl]
    exact congrArg (matFourierL2 d) (_root_.lp.single_apply_self
      (E := fun _ : Γ => MatL2 d) 2 γ u)
  · unfold v
    rw [_root_.lp.single_apply_ne _ _ _ heq,map_zero,if_neg heq]

lemma place_core (γ : Γ) (q : Simple D Γ) (hq : On (line γ) q) (u : MatL2 d)
    (hu : (matFourierL2 d u : RealMat d → ℂ) =ᵐ[volume] coeff e (line γ) q) :
    actualHaarCoreMap ρ D hD e he hdis q = place ρ γ u := by
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  refine (actualHaarCoreVector_spec ρ D hD e he hdis q t s).trans ?_
  change (fun x => coreRawField D q.val x t s) =ᵐ[volume.restrict D]
    fun x => partialCoefficients d (actualHaarToProduct ρ (place ρ γ u))
      (t*s⁻¹) (realDualAct ρ t x)
  rw [place_coeff]
  by_cases h : t*s⁻¹ = γ
  · rw [if_pos h]
    have h' := (betaAct_measurePreserving (ρ t)).quasiMeasurePreserving.ae hu
    filter_upwards [ae_mono (Measure.restrict_le_self (s := D)) h',ae_restrict_mem hD] with x hx hxD
    change coreRawField D q.val x t s = matFourierL2 d u (realDualAct ρ t x)
    change matFourierL2 d u (realDualAct ρ t x) = coeff e (line γ) q (realDualAct ρ t x) at hx
    rw [hx,coreRawField_inside D q.val ⟨x,hxD⟩,← he (⟨x,hxD⟩,t),coeff_read]
    change q.val ⟨x,hxD⟩ (t,s) = q.val ⟨x,hxD⟩ (t,γ⁻¹*t)
    rw [show γ⁻¹*t = s by rw [← h]; group]
  · rw [if_neg h]
    have h' := (betaAct_measurePreserving (ρ t)).quasiMeasurePreserving.ae
      (Lp.coeFn_zero ℂ 2 (volume : Measure (RealMat d)))
    filter_upwards [ae_mono (Measure.restrict_le_self (s := D)) h',ae_restrict_mem hD] with x hx hxD
    change coreRawField D q.val x t s = (0 : MatL2 d) (realDualAct ρ t x)
    change (0 : MatL2 d) (realDualAct ρ t x) = 0 at hx
    rw [hx,coreRawField_inside D q.val ⟨x,hxD⟩]
    by_contra hn
    obtain ⟨r,hr⟩ := hq ⟨x,hxD⟩ (t,s) hn
    change (r,γ⁻¹*r) = (t,s) at hr
    obtain ⟨ht,hs⟩ := Prod.mk.inj hr
    apply h
    rw [← ht,← hs]
    group

/-- The physically compact part of the old graph is jointly dense. -/
lemma ordinary_dense :
    (compactOrdinaryGraph ρ D hD hdis e he p).topologicalClosure =
      actualCommonHaarTrace D hD ρ e he hdis p := by
  refine all_dense hD p (actualHaarCoreMap ρ D hD e he hdis) (compactHaar ρ) ?_
  rintro q ⟨t,s⟩
  let γ := t*s⁻¹
  refine band_dense e (line γ) hD ρ he hdis p _ _ (place ρ γ) (place_cont ρ γ)
    (place_core ρ D hD hdis e he γ) (place_compact ρ γ) _ ?_
  apply point_on
  exact ⟨t,Prod.ext rfl (show γ⁻¹*t = s by unfold γ; group)⟩

def matrixLine (γ : Γ) (i j : K) : Band Γ (Γ × K) where
  row := ⟨fun t => (t,i),fun _ _ h => congrArg Prod.fst h⟩
  col := ⟨fun t => (γ⁻¹*t,j),fun _ _ h => mul_left_cancel (congrArg Prod.fst h)⟩

def matrixPlace (γ : Γ) (i j : K) (u : MatL2 d) : AmpPhysicalHaar ρ K :=
  fun k l => if k = i ∧ l = j then place ρ γ u else 0

lemma matrixPlace_cont (γ : Γ) (i j : K) : Continuous (matrixPlace ρ γ i j) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro l
  by_cases h : k = i ∧ l = j
  · simpa only [matrixPlace,if_pos h] using place_cont ρ γ
  · simpa only [matrixPlace,if_neg h] using
      (continuous_const : Continuous fun _ : MatL2 d => (0 : HaarHilbert (actualHaar ρ)))

lemma matrixPlace_compact (γ : Γ) (i j : K) (u : MatL2 d)
    (hu : ∃ f : RealMat d → ℂ, Continuous f ∧ HasCompactSupport f ∧
      (u : RealMat d → ℂ) =ᵐ[volume] f) : matrixPlace ρ γ i j u ∈ compactAmp (K := K) ρ := by
  intro k l
  unfold matrixPlace
  split_ifs
  · exact place_compact ρ γ u hu
  · exact (compactHaar ρ).zero_mem

lemma matrixPlace_core (γ : Γ) (i j : K) (q : Simple D (Γ × K))
    (hq : On (matrixLine γ i j) q) (u : MatL2 d)
    (hu : (matFourierL2 d u : RealMat d → ℂ) =ᵐ[volume] coeff e (matrixLine γ i j) q) :
    ampHaarCoreMap D hD ρ hdis e he q = matrixPlace ρ γ i j u := by
  funext k l
  change actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D k l q) =
    if k = i ∧ l = j then place ρ γ u else 0
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    refine place_core ρ D hD hdis e he γ _ ?_ u ?_
    · rintro x ⟨t,s⟩ hz
      obtain ⟨r,hr⟩ := hq x ((t,k),(s,l)) hz
      exact ⟨r,congrArg (fun z : (Γ × K) × (Γ × K) => (z.1.1,z.2.1)) hr⟩
    · refine hu.trans (Eventually.of_forall fun ξ => ?_)
      by_cases hx : ξ ∈ nonsingular d
      · simp only [coeff,dif_pos hx] <;> rfl
      · simp [coeff,hx]
  · have hz : ampSimpleSlice D k l q = 0 := by
      apply Subtype.ext
      ext x z
      rcases z with ⟨t,s⟩
      change q.val x ((t,k),(s,l)) = 0
      by_contra hn
      obtain ⟨r,hr⟩ := hq x ((t,k),(s,l)) hn
      exact h ⟨congrArg (fun z : (Γ × K) × (Γ × K) => z.1.2) hr.symm,
        congrArg (fun z : (Γ × K) × (Γ × K) => z.2.2) hr.symm⟩
    rw [hz,map_zero]

/-- The same assertion at each finite matrix level, keeping the old
amplification and its unnormalized trace. -/
lemma amplified_dense :
    (compactAmpGraph (K := K) ρ D hD hdis e he p).topologicalClosure =
      ampActualCommonGraph (K := K) D hD ρ hdis e he p := by
  refine all_dense hD p (ampHaarCoreMap (K := K) D hD ρ hdis e he) (compactAmp (K := K) ρ) ?_
  rintro q ⟨⟨t,i⟩,⟨s,j⟩⟩
  let γ := t*s⁻¹
  refine band_dense e (matrixLine γ i j) hD ρ he hdis p _ _ (matrixPlace ρ γ i j)
    (matrixPlace_cont ρ γ i j) (matrixPlace_core ρ D hD hdis e he γ i j)
    (matrixPlace_compact ρ γ i j) _ ?_
  apply point_on
  exact ⟨t,Prod.ext rfl (Prod.ext (show γ⁻¹*t = s by unfold γ; group) rfl)⟩

variable (M : RealMat d × Γ → ℂ) (hM : Measurable M) {C : ℝ} (hC : ∀ z, ‖M z‖ ≤ C)

include hDX hU in
theorem ordinary_budget (B : ℝ) (hB : 0 ≤ B) :
    Budget (actualCommonHaarTrace D hD ρ e he hdis p)
      (compactOrdinaryGraph ρ D hD hdis e he p) (haarGeneralMul ρ M hM hC) B ↔
    ∃ T : ActualTraceLpCompletion (Γ := Γ) D hD p →L[ℂ] ActualTraceLpCompletion (Γ := Γ) D hD p,
      ‖T‖ ≤ B ∧ IsActualFourierExtension D hD ρ hdis e he p M hM hC T := by
  have h := ordinary_tests_close ρ D hD hDX hU hdis e he p M hM hC B hB
  dsimp only at h
  rw [ordinary_dense] at h
  exact h.trans (ordinary ρ D hD hDX hU hdis e he p M hM hC B hB)

include hDX hU in
theorem amplified_budget (B : ℝ) (hB : 0 ≤ B) :
    Budget (ampActualCommonGraph (K := K) D hD ρ hdis e he p)
      (compactAmpGraph (K := K) ρ D hD hdis e he p) (ampPhysicalMul ρ M hM hC) B ↔
    ∃ T : ActualTraceLpCompletion (Γ := Γ × K) D hD p →L[ℂ]
        ActualTraceLpCompletion (Γ := Γ × K) D hD p,
      ‖T‖ ≤ B ∧ IsAmpActualFourierExtension (K := K) D hD ρ hdis e he p M hM hC T := by
  have h := amplified_tests_close (K := K) ρ D hD hDX hU hdis e he p M hM hC B hB
  dsimp only at h
  rw [amplified_dense] at h
  exact h.trans (amplified (K := K) ρ D hD hDX hU hdis e he p M hM hC B hB)

end CompactCore

/- An explicit Fin k formulation of the result, using the common graph norm.
   The separate identification with kernelNorm is not part of this definition. -/
namespace GraphKernels
open R407 Set GraphBudget CompactCore
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 380000

variable {Γ : Type} {K : Type*} {k : ℕ}
  [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
  [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]
  (ρ : Γ →* SL d) (a : Fin k ≃ K)

def Rep (u : AmpPhysicalHaar ρ K) (f : Kernels (RealMat d × Γ) k) : Prop :=
  ∀ i j, (actualHaarToProduct ρ (u (a i) (a j)) : RealMat d × Γ → ℂ)
    =ᵐ[volume.prod Measure.count] f i j

lemma unique {u v : AmpPhysicalHaar ρ K} {f : Kernels (RealMat d × Γ) k}
    (hu : Rep ρ a u f) (hv : Rep ρ a v f) : u = v := by
  funext i j
  obtain ⟨r,rfl⟩ := a.surjective i
  obtain ⟨s,rfl⟩ := a.surjective j
  exact (actualHaarToProduct ρ).injective (Lp.ext ((hu r s).trans (hv r s).symm))

lemma compact (u : AmpPhysicalHaar ρ K) :
    u ∈ compactAmp (K := K) ρ ↔ ∃ f : Kernels (RealMat d × Γ) k,
      (∀ i j, Continuous (f i j) ∧ HasCompactSupport (f i j)) ∧ Rep ρ a u f := by
  constructor
  · intro h
    have h' (i j : Fin k) : ∃ g : RealMat d × Γ → ℂ,
        Continuous g ∧ HasCompactSupport g ∧
        (actualHaarToProduct ρ (u (a i) (a j)) : RealMat d × Γ → ℂ)
          =ᵐ[volume.prod Measure.count] g := h (a i) (a j)
    choose g hg hc hr using h'
    exact ⟨g,fun i j => ⟨hg i j,hc i j⟩,hr⟩
  · rintro ⟨f,hf,hr⟩ i j
    obtain ⟨r,rfl⟩ := a.surjective i
    obtain ⟨s,rfl⟩ := a.surjective j
    exact ⟨f r s,(hf r s).1,(hf r s).2,hr r s⟩

variable (M : RealMat d × Γ → ℂ) (hM : Measurable M) {C : ℝ} (hC : ∀ z, ‖M z‖ ≤ C)

lemma multiply {u : AmpPhysicalHaar ρ K} {f : Kernels (RealMat d × Γ) k}
    (hu : Rep ρ a u f) :
    Rep ρ a (ampPhysicalMul ρ M hM hC u) (fun i j x => M x * f i j x) := by
  intro i j
  change (actualHaarToProduct ρ (haarGeneralMul ρ M hM hC (u (a i) (a j))) : RealMat d × Γ → ℂ)
    =ᵐ[volume.prod Measure.count] (fun x => M x * f i j x)
  rw [haarGeneralMul_coords]
  refine (boundedMulOp_ae M hM hC _).trans ?_
  filter_upwards [hu i j] with x hx
  exact congrArg (M x * ·) hx

variable (D : Set (RealMat d)) (hD : MeasurableSet D)
  (hDX : D ⊆ nonsingular d)
  (hU : ∀ x ∈ nonsingular d, ∃! z : D × Γ, realDualAct ρ z.2 z.1.val = x)
  (hdis : ∀ h : RealMat d → ℝ≥0∞, Measurable h →
    ∫⁻ ξ, h ξ ∂volume = ∫⁻ x in D, ∑' g : Γ, h (realDualAct ρ g x) ∂volume)
  (e : D × Γ ≃ᵐ nonsingular d) (he : ∀ z : D × Γ, (e z).val = realDualAct ρ z.2 z.1.val)
  (p : ℝ) [Fact (1 ≤ p)]

/-- A partial norm with value infinity outside the old common domain. -/
def gauge (f : Kernels (RealMat d × Γ) k) : ℝ≥0∞ :=
  ⨅ u : AmpPhysicalHaar ρ K, ⨅ _ : Rep ρ a u f,
  ⨅ x : ActualTraceLpCompletion (Γ := Γ × K) D hD p,
  ⨅ _ : (u,x) ∈ ampActualCommonGraph D hD ρ hdis e he p, ENNReal.ofReal ‖x‖

lemma finite (f : Kernels (RealMat d × Γ) k) :
    gauge ρ a D hD hdis e he p f < ⊤ ↔
      ∃ u : AmpPhysicalHaar ρ K, Rep ρ a u f ∧
        ∃ x, (u,x) ∈ ampActualCommonGraph D hD ρ hdis e he p := by
  unfold gauge
  constructor
  · intro h
    obtain ⟨u,h₁⟩ := iInf_lt_iff.mp h
    obtain ⟨hu,h₂⟩ := iInf_lt_iff.mp h₁
    obtain ⟨x,h₃⟩ := iInf_lt_iff.mp h₂
    obtain ⟨hx,_⟩ := iInf_lt_iff.mp h₃
    exact ⟨u,hu,x,hx⟩
  · rintro ⟨u,hu,x,hx⟩
    exact iInf_lt_iff.mpr ⟨u,iInf_lt_iff.mpr ⟨hu,
      iInf_lt_iff.mpr ⟨x,iInf_lt_iff.mpr ⟨hx,ENNReal.ofReal_lt_top⟩⟩⟩⟩

include hDX hU in
lemma gauge_eq {f : Kernels (RealMat d × Γ) k} {u : AmpPhysicalHaar ρ K}
    {x : ActualTraceLpCompletion (Γ := Γ × K) D hD p}
    (hu : Rep ρ a u f) (hx : (u,x) ∈ ampActualCommonGraph D hD ρ hdis e he p) :
    gauge ρ a D hD hdis e he p f = ENNReal.ofReal ‖x‖ := by
  unfold gauge
  apply le_antisymm
  · exact iInf_le_of_le u (iInf_le_of_le hu (iInf_le_of_le x (iInf_le_of_le hx le_rfl)))
  · refine le_iInf fun v => le_iInf fun hv => le_iInf fun y => le_iInf fun hy => ?_
    obtain rfl := unique ρ a hu hv
    rw [ampCommonGraph_functional D hD p ρ hDX hU hdis e he _ _ _ hx hy]

include hDX hU in
/-- Continuous compactly supported inputs in product coordinates. Both
the input and output norm use the old graph and the same finite budget. -/
theorem test_iff (B : ℝ) (hB : 0 ≤ B) :
    (∀ f : Kernels (RealMat d × Γ) k,
      (∀ i j, Continuous (f i j) ∧ HasCompactSupport (f i j)) →
      gauge ρ a D hD hdis e he p f < ⊤ →
      gauge ρ a D hD hdis e he p (fun i j x => M x * f i j x) ≤
        ENNReal.ofReal B * gauge ρ a D hD hdis e he p f) ↔
    ∃ T : ActualTraceLpCompletion (Γ := Γ × K) D hD p →L[ℂ]
        ActualTraceLpCompletion (Γ := Γ × K) D hD p,
      ‖T‖ ≤ B ∧ IsAmpActualFourierExtension (K := K) D hD ρ hdis e he p M hM hC T := by
  rw [← amplified_budget (K := K) ρ D hD hDX hU hdis e he p M hM hC B hB]
  constructor
  · rintro ht ⟨u,x⟩ ⟨hx,hc⟩
    obtain ⟨f,hf,hu⟩ := (compact ρ a u).mp hc
    have hfin := (finite ρ a D hD hdis e he p f).mpr ⟨u,hu,x,hx⟩
    have h := ht f hf hfin
    obtain ⟨v,hv,y,hy⟩ := (finite ρ a D hD hdis e he p _).mp
      (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
    rw [gauge_eq ρ a D hD hDX hU hdis e he p hv hy,
      gauge_eq ρ a D hD hDX hU hdis e he p hu hx, ← ENNReal.ofReal_mul hB] at h
    have hEq := unique ρ a hv (multiply ρ a M hM hC hu)
    rw [hEq] at hy
    exact ⟨y,hy,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (norm_nonneg _))).mp h⟩
  · intro hb f hf hfin
    obtain ⟨u,hu,x,hx⟩ := (finite ρ a D hD hdis e he p f).mp hfin
    obtain ⟨y,hy,hy'⟩ := hb (u,x) ⟨hx,(compact ρ a u).mpr ⟨f,hf,hu⟩⟩
    rw [gauge_eq ρ a D hD hDX hU hdis e he p (multiply ρ a M hM hC hu) hy,
      gauge_eq ρ a D hD hDX hU hdis e he p hu hx, ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal hy'

end GraphKernels

namespace GraphKernels
open R407
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 390000

variable {Γ : Type} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
  (ρ : Γ →* SL d) (Q : PaperRealizationDomain ρ) (p : ℝ) [Fact (1 ≤ p)]

local instance (k : ℕ) : MeasurableSpace (AmpCyclic k) := ⊤
local instance (k : ℕ) : MeasurableSingletonClass (AmpCyclic k) := ⟨fun _ => trivial⟩
local instance (k : ℕ) : TopologicalSpace (AmpCyclic k) := ⊥
local instance (k : ℕ) : DiscreteTopology (AmpCyclic k) := ⟨rfl⟩
local instance (k : ℕ) : BorelSpace (AmpCyclic k) := ⟨borel_eq_top_of_discrete.symm⟩

def level {k : ℕ} [NeZero k] (f : Kernels (RealMat d × Γ) k) :=
  gauge ρ (ampCyclicEquiv (l := k)) Q.D Q.hD Q.hdis Q.e Q.he p f

def Tests (M : RealMat d × Γ → ℂ) (B : ℝ) :=
  ∀ (k : ℕ) [NeZero k] (f : Kernels (RealMat d × Γ) k),
    (∀ i j, Continuous (f i j) ∧ HasCompactSupport (f i j)) →
    level ρ Q p f < ⊤ →
    level ρ Q p (fun i j x => M x * f i j x) ≤ ENNReal.ofReal B * level ρ Q p f

theorem tests_of_cb {M : RealMat d × Γ → ℂ} {hM : Measurable M}
    {C B : ℝ} {hC : ∀ z, ‖M z‖ ≤ C}
    (h : actualFourierCbBudget Q.D Q.hD ρ Q.hdis Q.e Q.he p M hM hC B) :
    Tests ρ Q p M B := by
  intro k hk
  letI := hk
  obtain ⟨T,hT,hB⟩ := h.2.2 k
  exact (test_iff ρ (ampCyclicEquiv (l := k)) M hM hC Q.D Q.hD Q.hDX Q.hU
    Q.hdis Q.e Q.he p B h.1).mpr ⟨T,hB,hT⟩

/-- The ordinary Schur test follows from level one. No ordinary Fourier
extension is added to the assumptions on the compact matrix tests. -/
theorem restrict_cb (M : RealMat d × Γ → ℂ) (hM : Measurable M)
    (hMc : ∀ g, Continuous fun x => M (x,g)) {C B : ℝ} (hC : ∀ z, ‖M z‖ ≤ C)
    (hB : 0 ≤ B) (h : Tests ρ Q p M B) :
    actualSchurCbBudget p (fun g => M (0,g)) B := by
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0,1))
  refine (actualSchurCbBudget_iff_rectangular p _ B).mpr ⟨hB,
    product_labels_to_rectangular_cb _ hp ?_⟩
  intro k hk
  letI := hk
  obtain ⟨T,hb,hT⟩ := (test_iff ρ (ampCyclicEquiv (l := k)) M hM hC Q.D Q.hD Q.hDX Q.hU
    Q.hdis Q.e Q.he p B hB).mp (h k)
  have hs := amp_actual_restriction_finiteLabelSchurBound Q.D Q.hD ρ Q.hDX Q.hU Q.hdis
    Q.e Q.he p Q.hpos Q.hHom M hM hMc hC0 hC T hT
  intro F A
  exact (hs F A).trans (mul_le_mul_of_nonneg_right hb
    (@finiteSchatten_nonneg F _ (schurLabelsDecEq F) p A))

theorem constant_cb (m : Γ → ℂ) {C B : ℝ} (hm : ∀ g, ‖m g‖ ≤ C) (hB : 0 ≤ B) :
    Tests ρ Q p (fun z => m z.2) B ↔ actualSchurCbBudget p m B := by
  constructor
  · exact restrict_cb ρ Q p _ ((measurable_of_countable m).comp measurable_snd)
      (fun g => by change Continuous (fun _ : RealMat d => m g); exact continuous_const) (fun z => hm z.2) hB
  · intro h
    exact tests_of_cb ρ Q p (actualSchurCbBudget_ambient Q.D Q.hD ρ Q.hdis Q.e Q.he p Q.hpos m hm h)

end GraphKernels


/- Insert inside PalomarR407 after AmbientBridge. -/

end PalomarR407
