module

public import Solution.FreeSchur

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
-- Matrix is now semireducible over its actual entrywise product space.
-- Use exactly the entrywise Lebesgue measure already identified by dx_eq.
@[reducible] local instance matrixEntryMeasure (n:ℕ) : MeasureSpace (V n) :=
  (MeasureSpace.pi : MeasureSpace (Fin n → Fin n → ℝ))
local instance matrixEntrySigmaFinite (n:ℕ) : SigmaFinite (volume : Measure (V n)) :=
  (show SigmaFinite (volume : Measure (R407.RealMat n)) from inferInstance)
local instance matrixEntryLocallyFinite (n:ℕ) : IsFiniteMeasureOnCompacts (volume : Measure (V n)) :=
  (show IsFiniteMeasureOnCompacts (volume : Measure (R407.RealMat n)) from inferInstance)
theorem subgroupCountable_of_discrete (Γ : Subgroup (SL d)) [DiscreteTopology Γ] : Countable Γ := by
  have he : Topology.IsInducing (R407.matRep Γ.subtype) := by
    have hi : Topology.IsInducing (fun g : SL d => (g : V d)) :=
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.isInducing
    exact hi.comp (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ Γ)).isInducing
  letI : DiscreteTopology (Set.range (R407.matRep Γ.subtype)) :=
    isDiscrete_iff_discreteTopology.mp (Topology.IsInducing.isDiscrete_range he)
  exact R407.countable_of_matRep Γ.subtype Subtype.val_injective


/- Requires R407.ActualOrbitHilbert and R407.ActualEveryAmplification. Insert inside PalomarR407. -/
namespace CoordinateBridge

open R407 R493 Set
open scoped FourierTransform SchwartzMap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 350000

/-- The Euclidean L² extension used by the orbit construction agrees with
Mathlib's extension because the Schwartz core is dense in the same L² space. -/
lemma fourier_eq {n : ℕ} (u : ActualL2 n) :
    actualFourierL2 n u = 𝓕 u := by
  refine (actualSchwartz_dense (n := n)).induction_on
    (p := fun v : ActualL2 n => actualFourierL2 n v = 𝓕 v) u
    (isClosed_eq (actualFourierL2 n).continuous
      (Lp.fourierTransformₗᵢ (DVec n) ℂ).continuous) ?_
  intro g
  change actualFourierL2 n (schwartzEmbed n g) = 𝓕 (g.toLp 2 volume)
  rw [actualFourierL2_on_schwartz, SchwartzMap.toLp_fourier_eq]
  rfl

/-- Identify the transform on L¹ ∩ L². Testing against smooth compactly
supported real functions avoids any pointwise inversion assumption. -/
lemma integral_formula {n : ℕ} (u : ActualL2 n)
    (hu : Integrable (u : DInput n)) :
    (actualFourierL2 n u : DInput n) =ᵐ[volume] 𝓕 (u : DInput n) := by
  rw [fourier_eq]
  have hcont : Continuous (𝓕 (u : DInput n)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hu
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
  intro g hg hc
  have hcs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hsm : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hcs.toSchwartzMap hsm
  calc
    _ = Lp.toTemperedDistribution (𝓕 u) G := by
      simp [G]
    _ = Lp.toTemperedDistribution u (𝓕 G) := by
      rw [← Lp.fourier_toTemperedDistribution_eq]
      rfl
    _ = ∫ x, u x * 𝓕 (G : DInput n) x := by
      rw [Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    _ = ∫ x, 𝓕 (u : DInput n) x * G x :=
      (actual_fourier_bilinear hu G.integrable).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [mul_comm]
      change (g x : ℂ) * _ = _
      exact Complex.coe_smul (g x) _

/-- This formula uses the exact negative 2π normalization of the challenge. -/
lemma matrix_integral_formula (u : MatL2 d) (f : V d → ℂ)
    (hf : Integrable f (volume : Measure (RealMat d)))
    (he : (u : V d → ℂ) =ᵐ[(volume : Measure (RealMat d))] f) :
    ∀ᵐ ξ ∂(volume : Measure (RealMat d)),
      matFourierL2 d u ξ = ∫ v, character v ξ * f v ∂dx d := by
  let e := matEuclideanMeas d
  have hp : MeasurePreserving e volume volume := matEuclidean_measurePreserving d
  let v := (matPullbackL2 d).symm u
  have hv : (v : DInput (d*d)) ∘ e =ᵐ[volume] f := by
    have h := lpPullbackEquiv_ae e hp v
    change (matPullbackL2 d v : RealMat d → ℂ) =ᵐ[volume] _ at h
    dsimp only [v] at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm.trans he
  have hi : Integrable (v : DInput (d*d)) :=
    (hp.integrable_comp_emb e.measurableEmbedding).mp (hf.congr hv.symm)
  have h1 := lpPullbackEquiv_ae e hp (actualFourierL2 (d*d) v)
  have h2 := hp.quasiMeasurePreserving.ae (integral_formula v hi)
  filter_upwards [h1,h2] with ξ hξ heξ
  refine hξ.trans (heξ.trans ?_)
  change 𝓕 (v : DInput (d*d)) (matEuclidean d ξ) = _
  rw [← matFourierIntegral_pullback, dx_eq]
  unfold matFourierIntegral
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  change v (matEuclidean d x) = f x at hx
  rw [hx]
  congr 1
  unfold character matPairing
  congr 1
  push_cast
  ring

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩
variable {Γ : Subgroup (SL d)} {D : Set (V d)} {k : ℕ}
variable [Countable Γ] [DiscreteTopology Γ]

abbrev labels (Γ : Subgroup (SL d)) (k : ℕ) :=
  (volume : Measure (RealMat d)).prod (Measure.count : Measure (Γ × Fin k))

lemma counts :
    (Measure.count : Measure Γ).prod (Measure.count : Measure (Fin k)) = Measure.count := by
  apply Measure.ext_of_singleton
  rintro ⟨g,i⟩
  rw [← singleton_prod_singleton, Measure.prod_prod, singleton_prod_singleton]
  simp

lemma associate :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (G Γ × Fin k) ≃ᵐ V d × Γ × Fin k)
      (ampMeasure (haar Γ) k) (labels Γ k) := by
  unfold labels ampMeasure haar
  rw [dx_eq, ← counts (Γ := Γ) (k := k)]
  exact measurePreserving_prodAssoc _ _ _

def orbitRead (z : (D × Γ × Γ) × Fin k) : V d × Γ × Fin k :=
  (beta z.1.2.1 z.1.1.val, z.1.2.1 * z.1.2.2, z.2)

/-- Measure change for the amplified coordinates, including the extra copy
of the group. The transversal is the one supplied by the caller. -/
lemma readout (hD : Domain Γ D) :
    MeasurableEmbedding (orbitRead (Γ := Γ) (D := D) (k := k)) ∧
      MeasurePreserving orbitRead (ampMeasure (orbitMeasure Γ D) k) (labels Γ k) := by
  letI : SigmaFinite (onSet D) := hD.2.2.2.1
  obtain ⟨e,he,hp⟩ := hD.2.2.2.2
  have hv : MeasurePreserving ((↑) : X d → V d) (onSet (X d))
      (volume : Measure (RealMat d)) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    unfold onSet
    rw [dx_eq, map_comap_subtypeVal (show MeasurableSet (X d) from measurableSet_det_ne d)]
    exact Measure.restrict_eq_self_of_ae_mem (ae_det_ne_zero d)
  have ht : MeasurePreserving (fun p : D × Γ => beta p.2 p.1.val)
      ((onSet D).prod Measure.count) (volume : Measure (RealMat d)) := by
    have he' : (fun p : D × Γ => beta p.2 p.1.val) = ((↑) : X d → V d) ∘ e :=
      funext fun p => (he p.1 p.2).symm
    rw [he']
    exact hv.comp hp
  have hm : Measurable (fun p : (D × Γ) × Γ => p.1.2 * p.2) :=
    (measurable_of_countable (fun p : Γ × Γ => p.1 * p.2)).comp
      (measurable_fst.snd.prodMk measurable_snd)
  letI : MeasurableMul Γ :=
    ⟨fun _ => measurable_of_countable _, fun _ => measurable_of_countable _⟩
  have hskew := ht.skew_product (g := fun p r => p.2 * r) (μc := (Measure.count : Measure Γ))
    (μd := (Measure.count : Measure Γ)) hm
    (Eventually.of_forall fun p => (measurePreserving_mul_left Measure.count p.2).map_eq)
  have hassoc := (measurePreserving_prodAssoc (onSet D) (Measure.count : Measure Γ)
    (Measure.count : Measure Γ)).symm MeasurableEquiv.prodAssoc
  have hread : MeasurePreserving orbitRead (ampMeasure (orbitMeasure Γ D) k) (labels Γ k) := by
    rw [←dx_eq] at hskew
    have hh := (associate (Γ:=Γ) (k:=k)).comp ((hskew.comp hassoc).prod
      (MeasurePreserving.id (Measure.count : Measure (Fin k))))
    exact hh
  refine ⟨?_, hread⟩
  letI : StandardBorelSpace D := hD.1.standardBorel
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  apply hread.measurable.measurableEmbedding
  rintro ⟨⟨x,t,r⟩,i⟩ ⟨⟨y,u,s⟩,j⟩ h
  have hpair : (x,t) = (y,u) := by
    apply e.injective
    apply Subtype.ext
    rw [he, he]
    exact congrArg Prod.fst h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hrs : t * r = t * s := congrArg (fun z => z.2.1) h
  have hij : i = j := congrArg (fun z => z.2.2) h
  rw [mul_left_cancel hrs, hij]

/-- The amplification index travels together with the group index throughout
the partial Fourier transform. The cyclic structure only supplies the
index instance of the countable partial-transform API. -/
lemma coordinates (hD : Domain Γ D) (k : ℕ) (hk : 1 ≤ k) :
    ∃ U : OrbitUnitary Γ D k, FourierCoordinates U := by
  let a : (G Γ × Fin k) ≃ᵐ V d × Γ × Fin k := MeasurableEquiv.prodAssoc
  have ha : MeasurePreserving a (ampMeasure (haar Γ) k) (labels Γ k) := associate
  let T := lpPullbackEquiv a.symm (ha.symm a)
  obtain ⟨hb,hb'⟩ := readout (k := k) hD
  let S := lpPullbackEmbedding orbitRead hb hb'
  letI : NeZero k := ⟨by omega⟩
  letI : Group (Fin k) := (ampCyclicEquiv (l := k)).group
  let P := partialFourierProduct (Γ := Γ × Fin k) d
  refine ⟨(T.trans P).trans S, ?_⟩
  intro h f hf hc he
  have hT : (T h : V d × Γ × Fin k → ℂ) =ᵐ[labels Γ k] f ∘ a.symm :=
    (lpPullbackEquiv_ae a.symm (ha.symm a) h).trans
      ((ha.symm a).quasiMeasurePreserving.ae he)
  let g (i : Γ × Fin k) (x : V d) := f ((x,i.1),i.2)
  have hsection (i : Γ × Fin k) :
      (fiberLp volume (T h) i : V d → ℂ) =ᵐ[(volume : Measure (RealMat d))] g i := by
    refine (fiberLp_ae volume (T h) i).trans ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hT] with x hx
    exact Measure.ae_count_iff.mp hx i
  have hi (i : Γ × Fin k) : Integrable (g i) (volume : Measure (RealMat d)) := by
    have hcont : Continuous (g i) :=
      hf.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    apply Continuous.integrable_of_hasCompactSupport (μ := (volume : Measure (RealMat d)))
      (show Continuous (fun x : RealMat d => g i x) from hcont)
    apply HasCompactSupport.of_support_subset_isCompact
      (hc.isCompact.image (continuous_fst.fst : Continuous (fun z : G Γ × Fin k => z.1.1)))
    exact fun x hx => ⟨((x,i.1),i.2),subset_tsupport f hx,rfl⟩
  have hcoeff : ∀ᵐ ξ ∂(volume : Measure (RealMat d)), ∀ i : Γ × Fin k,
      partialCoefficients d (T h) i ξ = ∫ v, character v ξ * g i v ∂dx d :=
    ae_all_iff.mpr fun i => matrix_integral_formula _ _ (hi i) (hsection i)
  have hprod := (Measure.quasiMeasurePreserving_fst
    (ν := (Measure.count : Measure (Γ × Fin k)))).ae hcoeff
  have h1 := lpPullbackEmbedding_ae orbitRead hb hb' (P (T h))
  have h2 := hb'.quasiMeasurePreserving.ae (partialFourierProduct_ae d (T h))
  have h3 := hb'.quasiMeasurePreserving.ae hprod
  filter_upwards [h1,h2,h3] with z h₁ h₂ h₃
  exact h₁.trans (h₂.trans (h₃ (orbitRead z).2))

end CoordinateBridge

theorem fourier_coordinates_exists {Γ : Subgroup (SL d)} {D : Set (V d)}
    (hdisc : DiscreteTopology Γ) (hD : Domain Γ D) (k : ℕ) (hk : 1 ≤ k) :
    ∃ U : OrbitUnitary Γ D k, FourierCoordinates U := by
  letI : DiscreteTopology Γ := hdisc
  letI : BorelSpace (SL d) := ⟨rfl⟩
  letI : Countable Γ := subgroupCountable_of_discrete Γ
  exact CoordinateBridge.coordinates hD k hk

/- Insert after the existing operator and field definitions, within PalomarR407. -/
namespace TraceBridge
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩

variable {Γ : Subgroup (SL d)} {D : Set (V d)} {k : ℕ}
variable [Countable Γ] [DiscreteTopology Γ]

lemma amp_right (g : G Γ) :
    MeasurePreserving (fun z : G Γ × Fin k => (mulG z.1 g, z.2))
      (ampMeasure (haar Γ) k) (ampMeasure (haar Γ) k) := by
  unfold ampMeasure haar
  rw [dx_eq]
  exact (R407.rightCoords_preserving Γ.subtype g.1 g.2).prod
    (MeasurePreserving.id (Measure.count : Measure (Fin k)))

lemma vn_sub {A B : Op (haar Γ) k}
    (ha : InVN (ambient Γ) A) (hb : InVN (ambient Γ) B) :
    InVN (ambient Γ) (A - B) := by
  intro g u v hv
  have he := (amp_right (k := k) g).quasiMeasurePreserving.ae (Lp.coeFn_sub (A u) (B u))
  filter_upwards [ha g u v hv, hb g u v hv, Lp.coeFn_sub (A v) (B v), he] with z hz hz' h1 h2
  change (A v - B v) z = (A u - B u) (mulG z.1 g, z.2)
  exact h1.trans ((congrArg₂ (· - ·) hz hz').trans h2.symm)

lemma amp_count_ae {P : Γ × Fin k → Prop}
    (h : ∀ᵐ z ∂ampMeasure (Measure.count : Measure Γ) k, P z) :
    ∀ z, P z := by
  have he := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod h)
  exact fun z => Measure.ae_count_iff.mp (he z.1) z.2

lemma entry_sub (F J : FiberOp Γ k) (i j : Γ × Fin k) :
    entry (F - J) i j = entry F i j - entry J i j :=
  amp_count_ae (P := fun z => (F (unitVec j) - J (unitVec j)) z =
    F (unitVec j) z - J (unitVec j) z) (Lp.coeFn_sub _ _) i

lemma bounded_sub {F J : D → FiberOp Γ k} (hf : BoundedField D F) (hj : BoundedField D J) :
    BoundedField D (F - J) := by
  obtain ⟨C, hc⟩ := hf.2
  obtain ⟨B, hb⟩ := hj.2
  refine ⟨fun i j => ?_, C + B, ?_⟩
  · simp only [Pi.sub_apply, entry_sub]
    exact (hf.1 i j).sub (hj.1 i j)
  · filter_upwards [hc, hb] with x hx hy
    exact (norm_sub_le _ _).trans (add_le_add hx hy)

/-- Remove every counting variable from the exceptional set. This implication
does not require measurability of the assertion on the product. -/
lemma orbit_all {P : (D × Γ × Γ) × Fin k → Prop}
    (h : ∀ᵐ z ∂ampMeasure (orbitMeasure Γ D) k, P z) :
    ∀ᵐ x ∂onSet D, ∀ t r : Γ, ∀ i : Fin k, P ((x,t,r),i) := by
  have h' : ∀ᵐ z ∂(onSet D).prod ((Measure.count : Measure Γ).prod Measure.count),
      ∀ᵐ i ∂(Measure.count : Measure (Fin k)), P (z,i) :=
    Measure.ae_ae_of_ae_prod h
  filter_upwards [Measure.ae_ae_of_ae_prod h'] with x hx
  intro t r
  have ht := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hx) t
  exact Measure.ae_count_iff.mp (Measure.ae_count_iff.mp ht r)

/-- The label r = 1 suffices for recovering the actual scalar entries. -/
lemma recover {U : OrbitUnitary Γ D k} {A : Op (haar Γ) k} {F : D → FiberOp Γ k}
    (ha : Represents U A F) (i j : Γ × Fin k) (h : Hilbert (haar Γ) k) :
    ∀ᵐ x ∂onSet D,
      (∀ l : Γ × Fin k, U h ((x,l.1,1),l.2) = if l = j then 1 else 0) →
      U (A h) ((x,i.1,1),i.2) = entry (F x) i j := by
  filter_upwards [orbit_all (ha h)] with x hx
  intro ht
  rw [hx i.1 1 i.2, tsum_eq_single j]
  · rw [ht j, if_pos rfl, mul_one]
  · intro l hl
    rw [ht l, if_neg hl, mul_zero]

variable [SigmaFinite (onSet D)]

/-- Use a finite-volume indicator in the base and one matrix unit in the
two counting variables. The span covers the base even at infinite volume. -/
lemma localized_vector (U : OrbitUnitary Γ D k) (j : Γ × Fin k) (n : ℕ) :
    ∃ h : Hilbert (haar Γ) k, ∀ᵐ x ∂onSet D, x ∈ spanningSets (onSet D) n →
      ∀ l : Γ × Fin k, U h ((x,l.1,1),l.2) = if l = j then 1 else 0 := by
  let S : Set ((D × Γ × Γ) × Fin k) :=
    (spanningSets (onSet D) n ×ˢ ({(j.1,1)} : Set (Γ × Γ))) ×ˢ {j.2}
  have hS : MeasurableSet S :=
    ((measurableSet_spanningSets _ _).prod (measurableSet_singleton _)).prod
      (measurableSet_singleton _)
  have hfin : ampMeasure (orbitMeasure Γ D) k S ≠ ⊤ := by
    unfold S ampMeasure orbitMeasure
    rw [Measure.prod_prod, Measure.prod_prod, ← Set.singleton_prod_singleton, Measure.prod_prod]
    simpa using (measure_spanningSets_lt_top (onSet D) n).ne
  let v := indicatorConstLp 2 hS.nullMeasurableSet hfin (1 : ℂ)
  refine ⟨U.symm v, ?_⟩
  rw [U.apply_symm_apply]
  have hv : (v : (D × Γ × Γ) × Fin k → ℂ) =ᵐ[ampMeasure (orbitMeasure Γ D) k]
      S.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  filter_upwards [orbit_all hv] with x hx
  intro hn l
  rw [hx l.1 1 l.2]
  simp [S, Set.indicator, hn, Prod.ext_iff]

/-- Recovery avoids subtracting two infinite sums without knowing whether
either is summable. First compare the action on individual columns. -/
lemma difference_entries {U : OrbitUnitary Γ D k} {A B : Op (haar Γ) k}
    {F J K : D → FiberOp Γ k} (ha : Represents U A F) (hb : Represents U B J)
    (hs : Represents U (A - B) K) (i j : Γ × Fin k) :
    ∀ᵐ x ∂onSet D, entry (K x) i j = entry ((F - J) x) i j := by
  have hlocal : ∀ n, ∀ᵐ x ∂onSet D, x ∈ spanningSets (onSet D) n →
      entry (K x) i j = entry ((F - J) x) i j := by
    intro n
    obtain ⟨h, ht⟩ := localized_vector U j n
    have hsub := orbit_all (Lp.coeFn_sub (U (A h)) (U (B h)))
    filter_upwards [ht, recover ha i j h, recover hb i j h, recover hs i j h, hsub]
      with x hx h1 h2 h3 h4
    intro hn
    have he := hx hn
    rw [Pi.sub_apply, entry_sub, ← h3 he, ← h1 he, ← h2 he, sub_apply,
      map_sub]
    exact h4 i.1 1 i.2
  filter_upwards [ae_all_iff.mpr hlocal] with x hx
  exact hx _ (mem_spanningSetsIndex (onSet D) x)

lemma represents_difference {U : OrbitUnitary Γ D k} {A B : Op (haar Γ) k}
    {F J K : D → FiberOp Γ k} (ha : Represents U A F) (hb : Represents U B J)
    (hs : Represents U (A - B) K) : Represents U (A - B) (F - J) := by
  have he : ∀ᵐ x ∂onSet D, ∀ i j, entry (K x) i j = entry ((F - J) x) i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => difference_entries ha hb hs i j
  have h1 : ∀ᵐ z ∂orbitMeasure Γ D, ∀ i j, entry (K z.1) i j = entry ((F - J) z.1) i j :=
    Measure.quasiMeasurePreserving_fst.ae he
  have h2 : ∀ᵐ z ∂ampMeasure (orbitMeasure Γ D) k,
      ∀ i j, entry (K z.1.1) i j = entry ((F - J) z.1.1) i j :=
    Measure.quasiMeasurePreserving_fst.ae h1
  intro h
  filter_upwards [hs h, h2] with z hz hz'
  rw [hz]
  exact tsum_congr fun j => congrArg (· * U h ((z.1.1,j.1,z.1.2.2),j.2)) (hz' _ j)

lemma distance {U : OrbitUnitary Γ D k} (hU : TraceModel U)
    {A B : Op (haar Γ) k} {F J : D → FiberOp Γ k}
    (ha : InVN (ambient Γ) A) (hb : InVN (ambient Γ) B)
    (hf : BoundedField D F) (hj : BoundedField D J)
    (hA : Represents U A F) (hB : Represents U B J) {p : ℝ} (hp : 1 ≤ p) :
    lp (ambient Γ) p (A - B) = fieldNorm D p (F - J) := by
  have hab := vn_sub ha hb
  obtain ⟨K, _, hs⟩ := (hU.2.1 (A - B)).mp hab
  exact (hU.2.2.2 _ _ hab (bounded_sub hf hj) (represents_difference hA hB hs)).2 p hp

/-- Both Cauchy directions use exactly the metric and class of sequences in
the statement. In particular the representatives need not have a preferred
choice of a pointwise version of their coefficients. -/
lemma complete {U : OrbitUnitary Γ D k} (hU : TraceModel U) (p : ℝ) (hp : 1 ≤ p) :
    CompleteIsometry U p := by
  refine ⟨?_, ?_, ?_⟩
  · intro A ha
    choose F hf hr using fun n => (hU.2.1 (A n)).mp (ha.1 n).1
    refine ⟨F, ⟨?_, ?_⟩, hr⟩
    · intro n
      refine ⟨hf n, ?_⟩
      rw [← (hU.2.2.2 _ _ (ha.1 n).1 (hf n) (hr n)).2 p hp]
      exact (ha.1 n).2
    · intro ε he
      obtain ⟨N, hN⟩ := ha.2 ε he
      refine ⟨N, ?_⟩
      intro m n hm hn
      rw [← distance hU (ha.1 m).1 (ha.1 n).1 (hf m) (hf n) (hr m) (hr n) hp]
      exact hN m n hm hn
  · intro F hf
    choose A ha hr using fun n => hU.2.2.1 (F n) (hf.1 n).1
    refine ⟨A, ⟨?_, ?_⟩, hr⟩
    · intro n
      refine ⟨ha n, ?_⟩
      rw [(hU.2.2.2 _ _ (ha n) (hf.1 n).1 (hr n)).2 p hp]
      exact (hf.1 n).2
    · intro ε he
      obtain ⟨N, hN⟩ := hf.2 ε he
      refine ⟨N, ?_⟩
      intro m n hm hn
      rw [distance hU (ha m) (ha n) (hf.1 m).1 (hf.1 n).1 (hr m) (hr n) hp]
      exact hN m n hm hn
  · intro A B F J ha hb hf hj hA hB
    exact congrArg (limUnder atTop) (funext fun n =>
      distance hU (ha.1 n).1 (hb.1 n).1 (hf.1 n).1 (hj.1 n).1 (hA n) (hB n) hp)

end TraceBridge

/-- Once a bounded trace model exists, completing it requires no further
representation-theoretic input. -/
theorem completion_from_model {Γ : Subgroup (SL d)} (hdisc : DiscreteTopology Γ)
    {D : Set (V d)} (hD : Domain Γ D) {k : ℕ}
    {U : OrbitUnitary Γ D k} (hU : TraceModel U) :
    ∀ p : ℝ, 1 ≤ p → CompleteIsometry U p := by
  letI : DiscreteTopology Γ := hdisc
  letI : Countable Γ := subgroupCountable_of_discrete Γ
  letI : SigmaFinite (onSet D) := hD.2.2.2.1
  exact TraceBridge.complete hU

/- Insert inside PalomarR407 after phase_core_unbounded. -/
section KernelNorm

variable {H : Type} [MeasurableSpace H] {k : ℕ}

lemma convolution_unique {R : Regular H} {f : Kernels H k} {A B : Op R.μ k}
    (ha : Convolution R f A) (hb : Convolution R f B) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [ha u, hb u] with z h1 h2 using h1.trans h2.symm

lemma kernelNorm_eq {R : Regular H} {f : Kernels H k} {A : Op R.μ k}
    (h : Convolution R f A) (p : ℝ) : kernelNorm R p f = lp R p A := by
  unfold kernelNorm
  apply le_antisymm (iInf_le_of_le A (iInf_le_of_le h le_rfl))
  refine le_iInf fun B => le_iInf fun hb => ?_
  rw [convolution_unique h hb]

end KernelNorm


end PalomarR407
