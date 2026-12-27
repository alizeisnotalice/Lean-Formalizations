module

public import Solution.Base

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

section FreePresentation

open R407 Set

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

/-- The upper triangular generator has label zero in the integral presentation. -/
def letters : Fin 2 ≃ Bool where
  toFun i := decide (i = 0)
  invFun b := if b then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- Changing the alphabet of reduced words preserves multiplication. -/
def relabel : FreeRankTwo ≃* FreeGroup Bool := FreeGroup.freeGroupCongr letters

/-- The two presentations give the same real matrices on every word. -/
private theorem relabel_eval (w : FreeRankTwo) :
    evaluateWord (relabel w) = realRankTwoEmbedding w := by
  have he : evaluateWord.comp relabel.toMonoidHom = realRankTwoEmbedding := by
    apply FreeGroup.ext_hom
    intro i
    change evaluateWord (FreeGroup.map letters (FreeGroup.of i)) = _
    rw [FreeGroup.map.of]
    apply Subtype.ext
    ext j k
    change (evaluateWord (FreeGroup.of (letters i))).val j k =
      ((rankTwoEmbedding (FreeGroup.of i)).val j k : ℝ)
    simp only [evaluateWord, rankTwoEmbedding, FreeGroup.lift_apply_of]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [letters, genA, genB, rankTwoGen, slA, slB, matA, matB]
  exact DFunLike.congr_fun he w

/-- The two real unipotents freely generate their image. -/
theorem evaluate_injective : Function.Injective evaluateWord := by
  intro u v h
  obtain ⟨x,rfl⟩ := relabel.surjective u
  obtain ⟨y,rfl⟩ := relabel.surjective v
  rw [relabel_eval, relabel_eval] at h
  exact congrArg relabel (realRankTwoEmbedding_injective h)

/-- The abstract rank-two word group identified with the specified matrix subgroup. -/
def freeEquiv : FreeRankTwo ≃* FreeSub :=
  relabel.trans (MonoidHom.ofInjective evaluate_injective)

/-- The inclusion of the word group into real matrices is unchanged by relabeling. -/
private theorem freeEquiv_val (g : FreeRankTwo) :
    (freeEquiv g).val = realRankTwoEmbedding g := relabel_eval g

/-- Changing letters can only shorten a word on reduction. -/
private theorem map_length_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (g : FreeGroup α) : (FreeGroup.map f g).norm ≤ g.norm := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := g), FreeGroup.map.mk]
  exact FreeGroup.norm_mk_le.trans (by simp [FreeGroup.norm])

/-- The minimum over word representatives agrees with reduced length. -/
private theorem free_length (g : FreeRankTwo) : wordLength (freeEquiv g) = g.norm := by
  have hl : (relabel g).norm = g.norm := by
    refine le_antisymm (map_length_le letters g) ?_
    have hr : (relabel.symm (relabel g)).norm ≤ (relabel g).norm :=
      map_length_le letters.symm (relabel g)
    rwa [MulEquiv.symm_apply_apply] at hr
  have he : {n | ∃ w : FreeGroup Bool, evaluateWord w = (freeEquiv g).val ∧
      w.toWord.length = n} = {g.norm} := by
    ext n
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hw' : w = relabel g := evaluate_injective hw
      rw [hw']
      exact hl
    · change n = g.norm → _
      rintro rfl
      exact ⟨relabel g,rfl,hl⟩
  rw [wordLength,he,csInf_singleton]

/-- The subgroup is the preimage of the integral representation in matrix coordinates. -/
private theorem free_as_preimage :
    (FreeSub : Set (SL 2)) =
      (fun g : SL 2 => (g : V 2)) ⁻¹' Set.range (matRep realRankTwoEmbedding) := by
  ext g
  constructor
  · intro h
    obtain ⟨w,hw⟩ := freeEquiv.surjective ⟨g,h⟩
    refine ⟨w,?_⟩
    have he : realRankTwoEmbedding w = g := (freeEquiv_val w).symm.trans
      (congrArg Subtype.val hw)
    exact congrArg (fun a : SL 2 => a.val) he
  · rintro ⟨w,hw⟩
    have he : realRankTwoEmbedding w = g := Subtype.ext hw
    exact ⟨relabel w,(relabel_eval w).trans he⟩

/-- The integral matrix image is closed in the real special linear group. -/
private theorem free_closed : IsClosed (FreeSub : Set (SL 2)) := by
  rw [free_as_preimage]
  have hc : IsClosed (Set.range (matRep realRankTwoEmbedding)) := rankTwoRealCoordinates_closed
  exact hc.preimage Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous

local instance slBorelTwo : BorelSpace (SL 2) := ⟨rfl⟩

local instance freeDisc : DiscreteTopology FreeSub := by
  refine (isDiscrete_iff_discreteTopology (s := (FreeSub : Set (SL 2)))).mp ?_
  rw [free_as_preimage]
  exact (isDiscrete_iff_discreteTopology.mpr explicit_rep_range_discrete).preimage
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.continuousOn
    Subtype.val_injective

local instance wordCount : Countable FreeRankTwo := by
  letI := explicit_rep_range_discrete
  exact countable_of_matRep realRankTwoEmbedding realRankTwoEmbedding_injective

local instance freeCount : Countable FreeSub := freeEquiv.surjective.countable

/-- Left multiplication by a fixed real matrix in the free subgroup is linear and continuous. -/
private def freeAction (g : FreeSub) : V 2 →L[ℝ] V 2 where
  toLinearMap := {
    toFun := fun x => (g.val : V 2) * x
    map_add' := fun x y => Matrix.mul_add _ x y
    map_smul' := by intro r x; exact Matrix.mul_smul _ _ _ }
  cont := matrixAction_cont FreeSub.subtype g

/-- The smooth group laws in product coordinates preserve Haar measure on both sides. -/
private theorem free_lie : LieAndUnimodular FreeSub := by
  refine ⟨freeDisc,inferInstance,fun s _ => ?_,fun s => ?_,fun x => ?_⟩
  · exact contDiff_fst.add ((freeAction s).contDiff.comp contDiff_snd)
  · exact (freeAction s⁻¹).contDiff.neg
  · unfold haar
    rw [dx_eq]
    exact ⟨leftCoords_preserving FreeSub.subtype x.1 x.2,
      rightCoords_preserving FreeSub.subtype x.1 x.2⟩

/-- The topological, algebraic and symbol assertions of Corollary 1.2. -/
theorem free_geometry :
    Function.Bijective evaluateWord.rangeRestrict ∧
    IsClosed (FreeSub : Set (SL 2)) ∧ LieAndUnimodular FreeSub ∧
    IsClosed (Set.range embedded) ∧ DiscreteTopology (Set.range embedded) ∧
    Function.Injective embedded ∧ (∀ s t, embedded (s * t) = mulG (embedded s) (embedded t)) ∧
    Symbol phase := by
  have hc : Continuous embedded := continuous_const.prodMk continuous_id
  have hi : Topology.IsInducing embedded :=
    Topology.IsInducing.of_comp hc continuous_snd Topology.IsInducing.id
  refine ⟨(MonoidHom.ofInjective evaluate_injective).bijective,free_closed,free_lie,?_,
    isDiscrete_iff_discreteTopology.mp hi.isDiscrete_range,?_,?_,?_,1,?_⟩
  · have he : Set.range embedded = Prod.fst ⁻¹' ({0} : Set (V 2)) := by
      ext ⟨x,g⟩
      simp [embedded,eq_comm]
    rw [he]
    exact isClosed_singleton.preimage continuous_fst
  · exact fun x y h => congrArg Prod.snd h
  · intro s t
    simp [embedded,mulG]
  · exact (continuous_of_discreteTopology
      (f := fun g : FreeSub => Complex.I ^ wordLength g)).comp continuous_snd
  · intro x
    simp [phase,norm_pow]

/-- A matrix set viewed inside the identity component of the semidirect product. -/
private def slice (W : Set (RealMat 2)) : Set (G FreeSub) := W ×ˢ {(1 : FreeSub)}

/-- Haar measure restricts to precisely Lebesgue measure on this component. -/
private theorem haar_slice (W : Set (RealMat 2)) :
    haar FreeSub (slice W) = (volume : Measure (RealMat 2)) W := by
  unfold haar slice
  rw [dx_eq,Measure.prod_prod,Measure.count_singleton,mul_one]
  rfl

/-- The conjugation test on a slice detects the identity label and the inverse action. -/
private theorem conjugate_mem (s : FreeRankTwo) (x : V 2) (g : FreeSub)
    (W : Set (RealMat 2)) :
    mulG (embedded (freeEquiv s)⁻¹) (mulG (x,g) (embedded (freeEquiv s))) ∈ slice W ↔
    matrixAction realRankTwoEmbedding s⁻¹ x ∈ W ∧ g = 1 := by
  have he : ((freeEquiv s)⁻¹).val = realRankTwoEmbedding s⁻¹ := by
    exact (congrArg Subtype.val (map_inv freeEquiv s).symm).trans (freeEquiv_val _)
  simp only [mulG,embedded,slice,Set.mem_prod,Set.mem_singleton_iff,
    mul_zero,add_zero,zero_add,he,inv_mul_eq_iff_eq_mul,mul_one,mul_eq_right] <;> rfl

/-- For a nonempty finite test set, the group overlap of any slice is the geometric ratio. -/
private theorem overlap_slice (F : Finset FreeRankTwo) (hF : F.Nonempty)
    (W : Set (RealMat 2)) :
    overlap (freeEquiv '' (F : Set FreeRankTwo)) (slice W) = geoRatio F W := by
  have he : {z : G FreeSub | ∀ s ∈ freeEquiv '' (F : Set FreeRankTwo),
      mulG (embedded s⁻¹) (mulG z (embedded s)) ∈ slice W} =
      slice (geometricInter realRankTwoEmbedding F W) := by
    ext ⟨x,g⟩
    have hx : x ∈ geometricInter realRankTwoEmbedding F W ↔
        ∀ s ∈ F, matrixAction realRankTwoEmbedding s⁻¹ x ∈ W := by
      simpa only [orbitFiber,Set.mem_setOf_eq,matrixAction_one,mul_one] using
        orbitFiber_inter_iff realRankTwoEmbedding F W x 1
    change (∀ s ∈ freeEquiv '' (F : Set FreeRankTwo),
      mulG (embedded s⁻¹) (mulG (x,g) (embedded s)) ∈ slice W) ↔
      x ∈ geometricInter realRankTwoEmbedding F W ∧ g = 1
    rw [hx]
    constructor
    · intro h
      obtain ⟨s,hs⟩ := hF
      exact ⟨fun t ht => ((conjugate_mem t x g W).mp (h _ ⟨t,ht,rfl⟩)).1,
        ((conjugate_mem s x g W).mp (h _ ⟨s,hs,rfl⟩)).2⟩
    · rintro ⟨h,hg⟩ _ ⟨s,hs,rfl⟩
      exact (conjugate_mem s x g W).mpr ⟨h s hs,hg⟩
  unfold overlap
  simp only [he,haar_slice,geoRatio]

/-- Disintegration gives the upper bound even for slices that are merely measurable. -/
private theorem measurable_ratio_le (F : Finset FreeRankTwo) (hF : F.Nonempty)
    (W : Set (RealMat 2)) (hm : MeasurableSet W) (hf : volume W < ⊤) :
    geoRatio F W ≤ finiteOverlap F := by
  letI := explicit_rep_range_discrete
  have hn := finiteOverlap_nonneg F hF
  have hb := geometric_overlap_upper realRankTwoEmbedding realRankTwoEmbedding_injective
    F hF W hm hf (finiteOverlap F) hn (fun U hU => finiteOverlap_ge F U hF hU)
  have hr := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf).ne hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hn] at hr
  unfold geoRatio
  by_cases h : volume W = 0
  · simpa [h] using hn
  · exact (div_le_iff₀ (ENNReal.toReal_pos h hf.ne)).mpr hr

/-- Any admissible basis eventually lies inside the identity component. Its eventual
lower bounds therefore obey the finite-set upper estimate. -/
private theorem eventual_le (F : Finset FreeRankTwo) (hF : F.Nonempty)
    (B : Set (Set (G FreeSub))) (hB : LocalBasis B) :
    ∀ a ∈ {a : ℝ | ∃ U ∈ B, ∀ W ∈ B, W ⊆ U →
      a ≤ overlap (freeEquiv '' (F : Set FreeRankTwo)) W}, a ≤ finiteOverlap F := by
  rintro a ⟨U,hU,ha⟩
  have hs : slice univ ∈ 𝓝 ((0,1) : G FreeSub) :=
    (isOpen_univ.prod (isOpen_discrete {(1 : FreeSub)})).mem_nhds ⟨mem_univ _,rfl⟩
  obtain ⟨Y,hY,hsub⟩ := hB.2 _ (inter_mem (hB.1 U hU).1 hs)
  let W : Set (RealMat 2) := (fun x : RealMat 2 => (x,(1 : FreeSub))) ⁻¹' Y
  have he : Y = slice W := by
    ext ⟨x,g⟩
    change (x,g) ∈ Y ↔ (x,(1 : FreeSub)) ∈ Y ∧ g = 1
    constructor
    · intro h
      have hg : g = 1 := (hsub h).2.2
      exact ⟨hg ▸ h,hg⟩
    · rintro ⟨h,rfl⟩
      exact h
  have hm : MeasurableSet W :=
    (hB.1 Y hY).2.1.preimage (measurable_id.prodMk measurable_const)
  have hf : volume W < ⊤ := by
    have hc : IsCompact (Prod.fst '' closure Y : Set (RealMat 2)) :=
      (hB.1 Y hY).2.2.1.image continuous_fst
    exact (measure_mono (show W ⊆ (Prod.fst '' closure Y : Set (RealMat 2))
      from fun x hx => ⟨(x,1),subset_closure hx,rfl⟩)).trans_lt hc.measure_lt_top
  have h := ha Y hY (fun _ hy => (hsub hy).1)
  rw [he,overlap_slice F hF] at h
  exact h.trans (measurable_ratio_le F hF W hm hf)

/-- The upper bound for the inner supremum over all eventual lower bounds. -/
private theorem basis_sup_le (F : Finset FreeRankTwo) (hF : F.Nonempty)
    (B : Set (Set (G FreeSub))) (hB : LocalBasis B) :
    sSup {a : ℝ | ∃ U ∈ B, ∀ W ∈ B, W ⊆ U →
      a ≤ overlap (freeEquiv '' (F : Set FreeRankTwo)) W} ≤ finiteOverlap F := by
  obtain ⟨Y,hY,_⟩ := hB.2 univ univ_mem
  exact csSup_le ⟨0,Y,hY,fun _ _ _ =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩ (eventual_le F hF B hB)

/-- A nested basis of symmetric bounded open matrix neighborhoods lifts to an
admissible basis of relatively compact group neighborhoods. -/
private theorem lift_basis (B : ℕ → Set (RealMat 2)) (hB : isLocalBasis B) :
    LocalBasis (Set.range (fun n => slice (B n))) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    obtain ⟨ho,h0,hb,hn⟩ := hB.1 n
    have hop : IsOpen (slice (B n)) := ho.prod (isOpen_discrete _)
    refine ⟨hop.mem_nhds ⟨h0,rfl⟩,ho.measurableSet.prod (measurableSet_singleton _),?_,?_⟩
    · unfold slice
      rw [closure_prod_eq]
      exact hb.isCompact_closure.prod isCompact_closure_singleton
    · have hi (x : V 2) : invG (x,(1 : FreeSub)) = (-x,1) := by
        simp [invG]
      ext ⟨x,g⟩
      constructor
      · rintro ⟨⟨y,a⟩,hy,he⟩
        have ha : a = 1 := hy.2
        subst a
        rw [hi] at he
        rw [← he]
        exact ⟨hn _ hy.1,rfl⟩
      · intro h
        have hg : g = 1 := h.2
        subst g
        exact ⟨(-x,1),⟨hn _ h.1,rfl⟩,by rw [hi,neg_neg]⟩
  · intro U hU
    have hc : Continuous (fun x : RealMat 2 => (x,(1 : FreeSub))) :=
      continuous_id.prodMk continuous_const
    have hm : (fun x : RealMat 2 => (x,(1 : FreeSub))) ⁻¹' U ∈ 𝓝 (0 : RealMat 2) :=
      (hc.tendsto 0) hU
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hm
    obtain ⟨n,hn⟩ := (hB.2.2 r hr).exists
    refine ⟨_,⟨n,rfl⟩,?_⟩
    rintro ⟨x,g⟩ h
    have hg : g = 1 := h.2
    subst g
    exact hs (hn h.1)

/-- Every admissible open matrix neighborhood has its ratio realized by an
entire group basis, since simultaneous dilations preserve conjugation overlap. -/
private theorem ratio_le_delta (F : Finset FreeRankTwo) (hF : F.Nonempty)
    (W : Set (RealMat 2)) (hW : neighborhoodOK W) :
    geoRatio F W ≤ delta (freeEquiv '' (F : Set FreeRankTwo)) := by
  obtain ⟨B,hB,he⟩ := actual_scaled_basis W hW
  have hL := lift_basis B hB
  unfold delta
  refine le_trans ?_ (le_csSup ?_ ⟨Set.range (fun n => slice (B n)),hL,rfl⟩)
  · refine le_csSup ⟨finiteOverlap F,eventual_le F hF _ hL⟩ ?_
    refine ⟨_,⟨0,rfl⟩,?_⟩
    rintro _ ⟨n,rfl⟩ _
    rw [overlap_slice F hF,he]
  · refine ⟨finiteOverlap F,?_⟩
    rintro _ ⟨Y,hY,rfl⟩
    exact basis_sup_le F hF Y hY

/-- The basis definition on the subgroup equals the combinatorial supremum of the
word group, including the upper estimate on arbitrary relatively compact measurable bases. -/
private theorem delta_free (F : Finset FreeRankTwo) (hF : F.Nonempty) :
    delta (freeEquiv '' (F : Set FreeRankTwo)) = finiteOverlap F := by
  apply le_antisymm
  · have hb : neighborhoodOK (Metric.ball (0 : RealMat 2) 1) := by
      refine ⟨Metric.isOpen_ball,by simp,Metric.isBounded_ball,?_⟩
      intro x hx
      simpa [Metric.mem_ball,dist_zero_right] using hx
    obtain ⟨B,hB,_⟩ := actual_scaled_basis _ hb
    unfold delta
    refine csSup_le ?_ ?_
    · exact ⟨_,Set.range (fun n => slice (B n)),lift_basis B hB,rfl⟩
    · rintro _ ⟨Y,hY,rfl⟩
      exact basis_sup_le F hF Y hY
  · unfold finiteOverlap
    refine csSup_le (s := {a:ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=overlapRatio F U}) ⟨_,{1},Finset.singleton_nonempty _,rfl⟩ ?_
    rintro _ ⟨U,hU,rfl⟩
    by_contra! h
    obtain ⟨W,hW,hnear⟩ := geometric_overlap_approx F U hF hU
      ((overlapRatio F U - delta (freeEquiv '' (F : Set FreeRankTwo))) / 2) (by linarith)
    linarith [ratio_le_delta F hF W hW]

/-- Every nonempty finite subset of the matrix group comes from a finite word set. -/
private theorem finite_lift (T : Set FreeSub) (ht : T.Finite) (hn : T.Nonempty) :
    ∃ F : Finset FreeRankTwo, F.Nonempty ∧ freeEquiv '' (F : Set FreeRankTwo) = T := by
  have hu := ht.image freeEquiv.symm
  refine ⟨hu.toFinset,hu.toFinset_nonempty.mpr (hn.image _),?_⟩
  rw [hu.coe_toFinset,Set.image_image]
  simp

/-- Intersections of left translates have the same cardinality in both presentations. -/
private theorem common_free (F U : Finset FreeRankTwo) (hF : F.Nonempty) :
    commonFraction (freeEquiv '' (F : Set FreeRankTwo))
      (freeEquiv '' (U : Set FreeRankTwo)) = overlapRatio F U := by
  have he : {x : FreeSub | ∀ s ∈ freeEquiv '' (F : Set FreeRankTwo),
      s⁻¹ * x ∈ freeEquiv '' (U : Set FreeRankTwo)} =
      freeEquiv '' (finIntersect F U : Set FreeRankTwo) := by
    ext x
    obtain ⟨w,rfl⟩ := freeEquiv.surjective x
    rw [freeEquiv.injective.mem_set_image,Finset.mem_coe,mem_finIntersect hF]
    constructor
    · intro h s hs
      have hu := h (freeEquiv s) ⟨s,hs,rfl⟩
      rw [← map_inv,← map_mul,freeEquiv.injective.mem_set_image] at hu
      exact hu
    · rintro h _ ⟨s,hs,rfl⟩
      exact ⟨s⁻¹ * w,h s hs,by rw [map_mul,map_inv]⟩
  unfold commonFraction overlapRatio
  rw [he,Set.ncard_image_of_injective _ freeEquiv.injective,
    Set.ncard_image_of_injective _ freeEquiv.injective,Set.ncard_coe_finset,Set.ncard_coe_finset]

/-- Inverse products and their growth ratios are invariant under the word isomorphism. -/
private theorem expansion_free (F U : Finset FreeRankTwo) :
    expansion (freeEquiv '' (F : Set FreeRankTwo))
      (freeEquiv '' (U : Set FreeRankTwo)) = expansionRatio F U := by
  have he : {x : FreeSub | ∃ s ∈ freeEquiv '' (F : Set FreeRankTwo),
      s * x ∈ freeEquiv '' (U : Set FreeRankTwo)} =
      freeEquiv '' (invMulSet F U : Set FreeRankTwo) := by
    ext x
    obtain ⟨w,rfl⟩ := freeEquiv.surjective x
    rw [freeEquiv.injective.mem_set_image,Finset.mem_coe,mem_invMulSet]
    constructor
    · rintro ⟨_,⟨s,hs,rfl⟩,hu⟩
      rw [← map_mul,freeEquiv.injective.mem_set_image] at hu
      exact ⟨s,hs,s*w,hu,inv_mul_cancel_left _ _⟩
    · rintro ⟨s,hs,u,hu,rfl⟩
      exact ⟨_,⟨s,hs,rfl⟩,u,hu,by rw [← map_mul,mul_inv_cancel_left]⟩
  unfold expansion expansionRatio
  rw [he,Set.ncard_image_of_injective _ freeEquiv.injective,
    Set.ncard_image_of_injective _ freeEquiv.injective,Set.ncard_coe_finset,Set.ncard_coe_finset]

/-- Finite nonempty test sets produce exactly the same values after relabeling. -/
private theorem finite_values (f : Set FreeSub → ℝ) (g : Finset FreeRankTwo → ℝ)
    (he : ∀ U : Finset FreeRankTwo, f (freeEquiv '' (U : Set FreeRankTwo)) = g U) :
    {a : ℝ | ∃ U : Set FreeSub, U.Finite ∧ U.Nonempty ∧ a = f U} =
    {a : ℝ | ∃ U : Finset FreeRankTwo, U.Nonempty ∧ a = g U} := by
  ext a
  constructor
  · rintro ⟨U,hU,hn,rfl⟩
    obtain ⟨T,ht,rfl⟩ := finite_lift U hU hn
    exact ⟨T,ht,he T⟩
  · rintro ⟨U,hn,rfl⟩
    exact ⟨_,U.finite_toSet.image freeEquiv,hn.to_set.image _,(he U).symm⟩

/-- The modulus on an arbitrary image set agrees with the local word modulus. -/
private theorem modulus_free (T : Set FreeRankTwo) : modulus (freeEquiv '' T) = localC T := by
  unfold modulus localC
  apply congrArg sInf
  ext a
  constructor
  · rintro ⟨U,hU,hn,hs,rfl⟩
    obtain ⟨F,hF,rfl⟩ := finite_lift U hU hn
    exact ⟨F,hF,(Set.image_subset_image_iff freeEquiv.injective).mp hs,
      by rw [delta_free F hF,localOverlap_eq_finite F hF]⟩
  · rintro ⟨F,hF,hs,rfl⟩
    exact ⟨_,F.finite_toSet.image freeEquiv,hF.to_set.image _,Set.image_mono hs,
      by rw [delta_free F hF,localOverlap_eq_finite F hF]⟩

/-- Closed word balls are transported with no rescaling of radius. -/
private theorem image_wordBall (R : ℕ) :
    freeEquiv '' (wordBall R : Set FreeRankTwo) = ball R := by
  ext x
  obtain ⟨g,rfl⟩ := freeEquiv.surjective x
  rw [freeEquiv.injective.mem_set_image,Finset.mem_coe,mem_wordBall,ball,
    Set.mem_setOf_eq,free_length]

/-- Theorem 1.3. Both finite-set descriptions of the overlap agree, with
the exact ball values and the vanishing modulus for the entire free group. -/
theorem local_overlap :
    (∀ F : Set FreeSub, F.Finite → F.Nonempty →
      delta F = sSup {z | ∃ U : Set FreeSub, U.Finite ∧ U.Nonempty ∧ z = commonFraction F U} ∧
      delta F = (sInf {z | ∃ U : Set FreeSub, U.Finite ∧ U.Nonempty ∧ z = expansion F U})⁻¹) ∧
    (∀ R : ℕ, delta (ball R) = ((3 : ℝ) ^ R)⁻¹ ∧
      modulus (ball R) = (3 : ℝ) ^ (-(R : ℝ) / 2)) ∧ modulus Set.univ = 0 := by
  refine ⟨?_,?_,?_⟩
  · intro T ht hn
    obtain ⟨F,hF,rfl⟩ := finite_lift T ht hn
    rw [delta_free F hF,
      finite_values (commonFraction (freeEquiv '' (F : Set FreeRankTwo)))
        (overlapRatio F) (fun U => common_free F U hF),
      finite_values (expansion (freeEquiv '' (F : Set FreeRankTwo)))
        (expansionRatio F) (expansion_free F)]
    exact ⟨rfl,finiteOverlap_reciprocal F hF⟩
  · intro R
    rw [← image_wordBall,delta_free _ (wordBall_nonempty R),
      ← localOverlap_eq_finite _ (wordBall_nonempty R),modulus_free]
    exact ⟨localOverlap_wordBall R,localC_wordBall R⟩
  · have he : freeEquiv '' (univ : Set FreeRankTwo) = univ :=
      Set.image_univ.trans (Set.range_eq_univ.mpr freeEquiv.surjective)
    rw [← he,modulus_free]
    exact localC_univ

end FreePresentation
section Schur

open R407
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

/-- The singular-value norm and the sum of the p/2 powers of the eigenvalues of
the adjoint product coincide, with no dimension-dependent normalization. -/
theorem schatten_eq_finiteSchatten {ι : Type} [Fintype ι] (p : ℝ) (A : Matrix ι ι ℂ) :
    schatten p A = finiteSchatten p A := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let T := A.toEuclideanLin
  have he : (A.conjTranspose * A).toEuclideanLin = T.adjoint.comp T := by
    dsimp only [T]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
    exact Matrix.toLpLin_mul_same 2 _ _
  have hc {L M : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι}
      (h : L = M) (hL : L.IsSymmetric) (hM : M.IsSymmetric) :
      hL.eigenvalues finrank_euclideanSpace = hM.eigenvalues finrank_euclideanSpace := by
    subst M
    rfl
  have hv (i : Fin (Fintype.card ι)) :
      (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues (e i) =
        T.singularValues i ^ 2 := by
    rw [T.sq_singularValues_fin finrank_euclideanSpace]
    change (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues₀ (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply,Matrix.IsHermitian.eigenvalues₀]
    exact congrFun (hc he
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.posSemidef_conjTranspose_mul_self A).1) T.isSymmetric_adjoint_comp_self) i
  unfold schatten finiteSchatten
  apply congrArg (fun x : ℝ => x ^ (1 / p))
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv]
  change T.singularValues i ^ p = (T.singularValues i ^ 2) ^ (p/2)
  rw [← Real.rpow_natCast,← Real.rpow_mul (T.singularValues_nonneg _)]
  congr 1
  norm_num <;> ring

/-- A nonzero test matrix has positive Schatten norm for positive exponents. -/
private theorem schatten_pos {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (h : A ≠ 0)
    {p : ℝ} (hp : 0 < p) : 0 < schatten p A := by
  rw [schatten_eq_finiteSchatten]
  exact lt_of_le_of_ne (finiteSchatten_nonneg p A)
    (fun hz => h ((finiteSchatten_definite A hp).mp hz.symm))

/-- Scalar multiplication multiplies the singular-value norm by the scalar modulus. -/
private theorem schatten_smul {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (z : ℂ)
    {p : ℝ} (hp : 0 < p) : schatten p (z • A) = ‖z‖ * schatten p A := by
  rw [schatten_eq_finiteSchatten,schatten_eq_finiteSchatten,finiteSchatten_smul _ _ hp]

/-- Testing a single entry of a two-point corner proves that a finite scalar Schur
bound yields a bounded continuous extension with the original restriction. -/
theorem extension_symbol (Γ : Subgroup (SL d)) (hdisc : DiscreteTopology Γ)
    (p : ℝ) (hp : 1 < p) (m : Γ → ℂ) (hm : schur p m 1 < ⊤) :
    Symbol (extend m) ∧ restrictSymbol (extend m) = m := by
  letI : DiscreteTopology Γ := hdisc
  unfold schur at hm
  obtain ⟨C,hC⟩ := iInf_lt_iff.mp hm
  obtain ⟨hbound,hfin⟩ := iInf_lt_iff.mp hC
  refine ⟨⟨(continuous_of_discreteTopology (f := m)).comp continuous_snd,C.toReal,?_⟩,rfl⟩
  intro x
  let F : Finset Γ := {x.2,1}
  let i : F × Fin 1 := (⟨x.2,by simp [F]⟩,0)
  let j : F × Fin 1 := (⟨1,by simp [F]⟩,0)
  let A : Matrix (F × Fin 1) (F × Fin 1) ℂ := Matrix.single i j 1
  have hn : A ≠ 0 := by
    intro hz
    have ht := congrArg (fun B : Matrix (F × Fin 1) (F × Fin 1) ℂ => B i j) hz
    simp [A] at ht
  have he : (Matrix.of fun a b : F × Fin 1 =>
      m (a.1.val * b.1.val⁻¹) * A a b) = m x.2 • A := by
    ext a b
    by_cases hab : i = a ∧ j = b
    · rcases hab with ⟨rfl,rfl⟩
      simp [i,j]
    · simp [A,Matrix.single_apply,hab]
  have hp' : 0 < p := lt_trans zero_lt_one hp
  have ha := schatten_pos A hn hp'
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top).ne (hbound F A)
  rw [he,schatten_smul _ _ hp',ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) ha.le)] at h
  exact le_of_mul_le_mul_right h ha

/-- The single phase has a uniform finite Schur bound over every matrix level in
the singular-value formulation, including repeated group labels. -/
theorem phase_schurCB (p : ℝ) (hp : 1 < p) :
    schurCB p (restrictSymbol phase) < ⊤ := by
  obtain ⟨C,hC,h⟩ := gppwFreePhaseSchur_all.{0} p hp
  unfold schurCB
  refine lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r := C))
  intro k
  unfold schur
  refine iInf_le_of_le (ENNReal.ofReal C) (iInf_le_of_le ?_ le_rfl)
  intro F A
  let w : (F × Fin (k+1)) → FreeRankTwo := fun i => freeEquiv.symm i.1.val
  have he : (Matrix.of fun i j : F × Fin (k+1) =>
      restrictSymbol phase (i.1.val * j.1.val⁻¹) * A i j) = gppwFreePhaseSchur w A := by
    ext i j
    have hg : i.1.val * j.1.val⁻¹ = freeEquiv (w i * (w j)⁻¹) := by
      simp [w]
    simp only [Matrix.of_apply,restrictSymbol,phase,hg,free_length,
      gppwFreePhaseSchur,freePhaseSymbol]
  rw [he,schatten_eq_finiteSchatten,schatten_eq_finiteSchatten,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal (h w A)

/-- The restriction of the fixed phase is unbounded on finite group-algebra
polynomials in word coordinates, measured by the discrete vector trace. -/
theorem phase_core_unbounded (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    FourierCoreUnbounded p (fun w => restrictSymbol phase (freeEquiv w)) := by
  have he : (fun w => restrictSymbol phase (freeEquiv w)) = freePhaseSymbol Complex.I := by
    funext w
    simp only [restrictSymbol,phase,free_length,freePhaseSymbol]
  rw [he]
  exact gppw_actual_FourierCoreUnbounded p hp hp2

end Schur

end PalomarR407
