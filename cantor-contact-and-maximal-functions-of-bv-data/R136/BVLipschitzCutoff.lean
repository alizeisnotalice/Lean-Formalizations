module

public import R136.BVFullLocality
public import R136.ActualWeakType
public import R136.DensityEndpoint
public import R136.ActualBlowupContradiction
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! ## R136.ActualAbsoluteContact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma strongApproxValue_abs {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L):strongApproxValue (fun y=>|u y|) x |L|:=by
  unfold strongApproxValue at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _=>zero_le)
  apply Eventually.of_forall
  intro r
  unfold posBallAvg
  apply mul_le_mul_left
  apply lintegral_mono
  intro y
  exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub _ _)

lemma strongAbs_locus_subset {d:ℕ} (u:BVSpace d→ℝ):
    strongContinuityLocus u⊆strongContinuityLocus (fun x=>|u x|):=by
  rintro x ⟨L,hL⟩
  exact ⟨_,strongApproxValue_abs hL⟩

/-- The true variation of |u| agrees with that of u on the entire canonical
strong approximate continuity locus, without invoking a BV chain rule. -/
theorem absolute_mass_eq_strongLocus {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:Integrable u volume) (G:PolarGradient univ u) (H:PolarGradient univ (fun x=>|u x|)):
    G.mass.restrict (strongContinuityLocus u)=H.mass.restrict (strongContinuityLocus u):=by
  let S:=strongContinuityLocus u
  let L:=actualPreciseRep u
  let A:=S∩{x|0 ≤ L x}
  let B:=S∩{x|L x<0}
  have hS:MeasurableSet S:=strongContinuityLocus_measurable hu
  have hL:Measurable L:=actualPreciseRep_measurable hu
  have hA:MeasurableSet A:=hS.inter (measurableSet_le measurable_const hL)
  have hB:MeasurableSet B:=hS.inter (measurableSet_lt hL measurable_const)
  have hAB:Disjoint A B:=by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (show 0≤ L x from hx.2)) (show L x<0 from hy.2)
  have hCover:S=A∪B:=by
    ext x
    change x∈S↔(x∈S ∧ 0 ≤ L x) ∨ (x∈S ∧ L x<0)
    rw [←and_or_left]
    exact ⟨fun h=>⟨h,le_or_gt 0 (L x)⟩,And.left⟩
  have hP(x:BVSpace d) (hx:x∈S):strongApproxValue u x (L x):=by
    change x∈strongContinuityLocus u at hx
    rwa [strongContinuityLocus_canonical hu] at hx
  have heA:G.mass.restrict A=H.mass.restrict A:=by
    apply actualBV_mass_eq_on_strongContact hu.locallyIntegrable hu.abs.locallyIntegrable G H hA
    intro x hx
    refine ⟨L x,hP x hx.1,?_⟩
    simpa only [abs_of_nonneg (show 0≤ L x from hx.2)] using strongApproxValue_abs (hP x hx.1)
  have heB:G.mass.restrict B=H.mass.restrict B:=by
    change (negativePolar G).mass.restrict B=_
    apply actualBV_mass_eq_on_strongContact hu.neg.locallyIntegrable hu.abs.locallyIntegrable (negativePolar G) H hB
    intro x hx
    refine ⟨-L x,strongApproxValue_neg (hP x hx.1),?_⟩
    simpa only [abs_of_neg (show L x<0 from hx.2)] using strongApproxValue_abs (hP x hx.1)
  change G.mass.restrict S=H.mass.restrict S
  rw [hCover,Measure.restrict_union hAB hB,Measure.restrict_union hAB hB,heA,heB]

/-- Strict noncentred maximal detachment holds for |u| at |Du|-almost every
genuine strong approximate continuity point of any integrable real BV input. -/
theorem absolute_strongLocus_strict_contact {d:ℕ} [Nonempty (Fin d)]
    (α:ℝ) (hα:0<α) {u:BVSpace d→ℝ} (hu:Integrable u volume) (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass.restrict (strongContinuityLocus u),
      ENNReal.ofReal |actualPreciseRep u x|< posMax α (fun y=>ENNReal.ofReal |u y|) x:=by
  obtain ⟨H,hH⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  rw [absolute_mass_eq_strongLocus hu G H]
  have Hc:=actual_strongContinuity_strict_contact α hα hu.abs (fun _=>abs_nonneg _) H
  have hc:=ae_mono (Measure.restrict_mono (strongAbs_locus_subset u) (le_refl _)) Hc
  filter_upwards [hc,ae_restrict_mem (μ:=H.mass) (strongContinuityLocus_measurable hu)] with x hx hxS
  have hL:strongApproxValue u x (actualPreciseRep u x):=by
    rwa [strongContinuityLocus_canonical hu] at hxS
  rw [←strongApproxValue_eq_preciseRep hu.abs x (strongApproxValue_abs hL)]
  exact hx

end
end R136

end

/-! ## R136.BVActualDiffuse -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Every measure annihilating finite codimension-one Hausdorff measure sets
sees genuine strong approximate continuity of an integrable BV input almost
everywhere. This proves the diffuse concentration bridge by actual
finite-perimeter layers, Vitali covers, vanishing high-level budgets and
mean-oscillation estimates, without postulating the BV structure theorem. -/
theorem actualBV_diffuse_strongApprox_measurable_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:Integrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,∃ L:ℝ,strongApproxValue u x L:=by
  obtain ⟨t,hDense,hLevel⟩:=actualBV_dense_good_levels_ae hm hu.locallyIntegrable G ν hν
  have hOsc:=actualBV_mean_oscillation_diffuse_ae hu.locallyIntegrable G ν hν
  have hp:ν (approxPlusInfinity u)=0:=hν _ ((actualBV_plusInfinity_hausdorff_null hm hu G).trans_lt (by simp))
  have hn:ν (approxPlusInfinity (fun y=> -u y))=0:=hν _
    ((actualBV_plusInfinity_hausdorff_null hm.neg hu.neg (negativePolar G)).trans_lt (by simp))
  have hpAE:∀ᵐ x ∂ν,x∉approxPlusInfinity u:=by rw [ae_iff];simpa using hp
  have hnAE:∀ᵐ x ∂ν,x∉approxPlusInfinity (fun y=> -u y):=by rw [ae_iff];simpa using hn
  filter_upwards [hLevel,hOsc,hpAE,hnAE] with x hx hox hpx hnx
  exact strong_approx_of_dense_finite_levels hu.locallyIntegrable x hpx hnx hox t hDense hx

def polarGradient_ae_congr {d:ℕ} {u w:BVSpace d→ℝ} (G:PolarGradient univ u)
    (h:u=ᵐ[(volume:Measure (BVSpace d))]w):PolarGradient univ w where
  mass:=G.mass
  finite:=G.finite
  supported:=G.supported
  polar:=G.polar
  polar_measurable:=G.polar_measurable
  polar_unit:=G.polar_unit
  ibp:=by
    intro φ hφ hK hD v
    rw [←G.ibp φ hφ hK hD v]
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with x hx
    change w x*fderiv ℝ φ x v=u x*fderiv ℝ φ x v
    rw [hx]

lemma strongApproxValue_ae_congr {d:ℕ} {u w:BVSpace d→ℝ}
    (h:u=ᵐ[(volume:Measure (BVSpace d))]w) {x:BVSpace d} {L:ℝ}
    (hL:strongApproxValue u x L):strongApproxValue w x L:=by
  unfold strongApproxValue at *
  convert hL using 1
  funext r
  unfold posBallAvg
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with y hy
  change ENNReal.ofReal |w y-L|=ENNReal.ofReal |u y-L|
  rw [hy]

theorem actualBV_diffuse_strongApprox_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:Integrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,∃ L:ℝ,strongApproxValue u x L:=by
  let U:=hu.1.mk u
  have hU:Measurable U:=hu.1.stronglyMeasurable_mk.measurable
  have he:u=ᵐ[(volume:Measure (BVSpace (n+1)))]U:=hu.1.ae_eq_mk
  have hUi:Integrable U volume:=hu.congr he
  have H:=actualBV_diffuse_strongApprox_measurable_ae hU hUi (polarGradient_ae_congr G he) ν hν
  filter_upwards [H] with x hx
  obtain ⟨L,hL⟩:=hx
  exact ⟨L,strongApproxValue_ae_congr he.symm hL⟩

/-- True strong approximate continuity also holds for every Lebesgue-a.e.
locally integrable function, from Mathlib's actual Vitali differentiation. -/
theorem actualStrongApprox_lebesgue_ae {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume):∀ᵐ x ∂volume,strongApproxValue u x (u x):=by
  have H:=(Besicovitch.vitaliFamily (volume:Measure (BVSpace d))).ae_tendsto_lintegral_enorm_sub_div hu
  filter_upwards [H] with x hx
  have ht:=hx.comp (Besicovitch.tendsto_filterAt volume x)
  unfold strongApproxValue
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he:closedBall x r=ᵐ[(volume:Measure (BVSpace d))] ball x r:=by
    exact (ae_eq_of_subset_of_measure_ge (μ:=(volume:Measure (BVSpace d))) ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  change (∫⁻ y in closedBall x r,‖u y-u x‖ₑ)/volume (closedBall x r)=posBallAvg (fun y=>ENNReal.ofReal |u y-u x|) x r
  rw [Measure.restrict_congr_set he,Measure.addHaar_closedBall_eq_addHaar_ball]
  simp only [posBallAvg,←ofReal_norm,Real.norm_eq_abs]

end
end R136

end

/-! ## R136.CanonicalHausdorffDiffuse -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- For any finite actual Borel measure, there is a measurable countable
finite-Hausdorff-measure core that captures all mass on such sets. -/
theorem finiteMeasure_Hcore_exists {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):
    ∃ A:ℕ→Set (BVSpace d), (∀ k,MeasurableSet (A k) ∧ μH[(n:ℝ)] (A k)<⊤) ∧
      ∀ S:Set (BVSpace d),μH[(n:ℝ)] S<⊤→μ (S\⋃k,A k)=0:=by
  let Z:Set ℝ:={z|∃ A:Set (BVSpace d),MeasurableSet A ∧ μH[(n:ℝ)] A<⊤ ∧ z=(μ A).toReal}
  have hZne:Z.Nonempty:=⟨0,∅,MeasurableSet.empty,by simp,by simp⟩
  have hZbd:BddAbove Z:=by
    refine ⟨(μ univ).toReal,?_⟩
    rintro z ⟨A,hAm,hAH,hz⟩
    rw [hz]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
  let L:=sSup Z
  have H(k:ℕ):∃ A:Set (BVSpace d),MeasurableSet A ∧ μH[(n:ℝ)] A<⊤ ∧ L-1/((k:ℝ)+1)<(μ A).toReal:=by
    obtain ⟨z,hz,hL⟩:=exists_lt_of_lt_csSup hZne (sub_lt_self L (by positivity:0<1/((k:ℝ)+1)))
    obtain ⟨A,hAm,hAH,he⟩:=hz
    exact ⟨A,hAm,hAH,he ▸ hL⟩
  choose A hAm hAH hAμ using H
  let B:=⋃k,A k
  have hBm:MeasurableSet B:=MeasurableSet.iUnion hAm
  have hNull(S:Set (BVSpace d)) (hSm:MeasurableSet S) (hSH:μH[(n:ℝ)] S<⊤):μ (S\B)=0:=by
    have Hk(k:ℕ):(μ (S\B)).toReal≤1/((k:ℝ)+1):=by
      have hU:MeasurableSet (A k∪S):=(hAm k).union hSm
      have hUH:μH[(n:ℝ)] (A k∪S)<⊤:=(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hAH k,hSH⟩)
      have hL:(μ (A k∪S)).toReal≤ L:=le_csSup hZbd ⟨_,hU,hUH,rfl⟩
      have hDisj:Disjoint (A k) (S\B):=by
        rw [Set.disjoint_left]
        intro x hx hy
        exact hy.2 (mem_iUnion.mpr ⟨k,hx⟩)
      have H:μ (A k)+μ (S\B)≤μ (A k∪S):=by
        rw [←measure_union hDisj (hSm.diff hBm)]
        exact measure_mono (union_subset_union le_rfl (diff_subset))
      have H':=(ENNReal.toReal_mono (measure_ne_top μ _) H)
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at H'
      linarith [hAμ k]
    have h0:(μ (S\B)).toReal≤0:=ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat Hk
    by_contra h
    exact (ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top μ _⟩) (le_antisymm h0 ENNReal.toReal_nonneg)
  refine ⟨A,fun k=>⟨hAm k,hAH k⟩,?_⟩
  intro S hS
  let T:=toMeasurable (μH[(n:ℝ)]) S
  have hTm:MeasurableSet T:=measurableSet_toMeasurable _ _
  have hTH:μH[(n:ℝ)] T<⊤:=by simpa [T,measure_toMeasurable] using hS
  exact measure_mono_null (Set.diff_subset_diff_left (subset_toMeasurable _ _)) (hNull T hTm hTH)

def HcorePieces {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):ℕ→Set (BVSpace d):=
  Classical.choose (finiteMeasure_Hcore_exists μ n)
lemma HcorePieces_spec {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):
    (∀ k,MeasurableSet (HcorePieces μ n k) ∧ μH[(n:ℝ)] (HcorePieces μ n k)<⊤) ∧
      ∀ S:Set (BVSpace d),μH[(n:ℝ)] S<⊤→μ (S\⋃k,HcorePieces μ n k)=0:=
  Classical.choose_spec (finiteMeasure_Hcore_exists μ n)

def Hcore {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):Set (BVSpace d):=
  ⋃ k,HcorePieces μ n k
lemma Hcore_measurable {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):MeasurableSet (Hcore μ n):=
  MeasurableSet.iUnion (fun k=>(HcorePieces_spec μ n).1 k |>.1)

def HdiffusePart {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):Measure (BVSpace d):=
  μ.restrict (Hcore μ n)ᶜ
lemma HdiffusePart_le {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):HdiffusePart μ n≤μ:=
  Measure.restrict_le_self
lemma HdiffusePart_null {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (S:Set (BVSpace d)) (hS:μH[(n:ℝ)] S<⊤):HdiffusePart μ n S=0:=by
  rw [HdiffusePart,Measure.restrict_apply' (Hcore_measurable μ n).compl]
  exact (HcorePieces_spec μ n).2 S hS
lemma HdiffusePart_maximal {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (ν:Measure (BVSpace d)) (hν:ν≤μ)
    (hH:∀ A:Set (BVSpace d),μH[(n:ℝ)] A<⊤→ν A=0):
    ν≤ HdiffusePart μ n:=by
  have hB:ν (Hcore μ n)=0:=measure_iUnion_null (fun k=>hH _ ((HcorePieces_spec μ n).1 k).2)
  have hEq:ν.restrict (Hcore μ n)ᶜ=ν:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];simpa using hB)
  rw [←hEq]
  exact Measure.restrict_mono (le_refl _) hν

end
end R136

end

/-! ## R136.ActualDiffuseDetachment -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual uniform dyadic detachment on every diffuse measure dominated by
the input variation (sum of a Lebesgue-a.c. and a codimension-one diffuse
measure). Nothing about the strong representative is an extra hypothesis:
it follows from the actual BV layer and Hausdorff arguments. -/
theorem actual_diffuse_detachment_limsup {n:ℕ} (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace (n+1)→ℝ),Integrable u volume→
      ∀ (G:PolarGradient univ u) (μa μc:Measure (BVSpace (n+1))),
        μa≤ G.mass→μc≤ G.mass→μa≪volume→
        (∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→μc A=0)→
        ∀ᵐ x ∂(μa+μc),(η:EReal) ≤ limsup (fun k:ℕ=>(((apertureAvg α u (dyadicRadius k) x-actualPreciseRep u x)/
          ((dyadicRadius k/(dyadicRadius k)^(n+1))*(G.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop:=by
  obtain ⟨η,hη,H⟩:=actual_strongContinuity_detachment_limsup (d:=n+1) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G μa μc ha hc hAa hCc
  have hS:=strongContinuityLocus_measurable hu
  have HH:=H u hu G
  rw [ae_restrict_iff' hS] at HH
  have hA:∀ᵐ x ∂μa,x∈strongContinuityLocus u:=by
    filter_upwards [hAa.ae_le (actualStrongApprox_lebesgue_ae hu.locallyIntegrable)] with x hx
    exact ⟨u x,hx⟩
  have hC:∀ᵐ x ∂μc,x∈strongContinuityLocus u:=actualBV_diffuse_strongApprox_ae hu G μc hCc
  rw [ae_add_measure_iff]
  constructor
  · filter_upwards [ae_mono ha HH,hA] with x hx hs
    exact hx hs
  · filter_upwards [ae_mono hc HH,hC] with x hx hs
    exact hx hs

/-- Real signed BV strict detachment on every codimension-one diffuse
measure dominated by the actual variation. The absolute-value variation
transfer is proved, not assumed. -/
theorem actual_diffuse_absolute_strict_contact {n:ℕ} (α:ℝ) (hα:0<α)
    {u:BVSpace (n+1)→ℝ} (hu:Integrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:ν≤ G.mass)
    (hH:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,ENNReal.ofReal |actualPreciseRep u x|< posMax α (fun y=>ENNReal.ofReal |u y|) x:=by
  have HH:=absolute_strongLocus_strict_contact α hα hu G
  rw [ae_restrict_iff' (strongContinuityLocus_measurable hu)] at HH
  filter_upwards [ae_mono hν HH,actualBV_diffuse_strongApprox_ae hu G ν hH] with x hx hs
  exact hx hs

end
end R136

end

/-! ## R136.ActualCantorMass -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- Actual Lebesgue absolutely continuous variation (Radon-Nikodym part). -/
def actualACMass {d:ℕ} (μ:Measure (BVSpace d)):Measure (BVSpace d):=
  volume.withDensity (μ.rnDeriv volume)

/-- Canonical diffuse singular variation: the largest singular submeasure
annihilating every finite codimension-one Hausdorff-measure set. Equivalently
this is the usual BV Cantor variation after identification of the jump part. -/
def actualCantorMass {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):Measure (BVSpace d):=
  HdiffusePart (μ.singularPart volume) n

lemma actualACMass_le {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:actualACMass μ≤μ:=
  Measure.withDensity_rnDeriv_le μ volume

lemma actualCantorMass_le {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):actualCantorMass μ n≤μ:=
  (HdiffusePart_le _ _).trans (μ.singularPart_le volume)

lemma actualACMass_ac {d:ℕ} (μ:Measure (BVSpace d)):actualACMass μ≪volume:=
  withDensity_absolutelyContinuous _ _

lemma actualCantorMass_singular {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):
    actualCantorMass μ n⟂ₘ volume:=
  (μ.mutuallySingular_singularPart volume).mono_ac (Measure.absolutelyContinuous_of_le (HdiffusePart_le _ n)) AbsolutelyContinuous.rfl

lemma actualCantorMass_null {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (S:Set (BVSpace d)) (hS:μH[(n:ℝ)] S<⊤):actualCantorMass μ n S=0:=
  HdiffusePart_null _ _ S hS

lemma submeasure_singular_le_part {d:ℕ} {μ ν:Measure (BVSpace d)} [IsFiniteMeasure μ]
    (hν:ν≤μ) (hSing:ν⟂ₘ volume):ν≤μ.singularPart volume:=by
  obtain ⟨S,hSm,hS,hV⟩:=hSing
  have hEq:ν.restrict Sᶜ=ν:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];simpa using hS)
  have hAC:actualACMass μ Sᶜ=0:=actualACMass_ac μ hV
  have hA0:(actualACMass μ).restrict Sᶜ=0:=Measure.restrict_eq_zero.mpr hAC
  calc
    ν=ν.restrict Sᶜ:=hEq.symm
    _≤μ.restrict Sᶜ:=Measure.restrict_mono (le_refl _) hν
    _=(actualACMass μ+μ.singularPart volume).restrict Sᶜ:=by rw [actualACMass,Measure.rnDeriv_add_singularPart]
    _=(μ.singularPart volume).restrict Sᶜ:=by rw [Measure.restrict_add,hA0,zero_add]
    _≤_:=Measure.restrict_le_self

lemma actualCantorMass_maximal {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (ν:Measure (BVSpace d)) (hν:ν≤μ) (hSing:ν⟂ₘ volume)
    (hH:∀ A:Set (BVSpace d),μH[(n:ℝ)] A<⊤→ν A=0):ν≤ actualCantorMass μ n:=
  HdiffusePart_maximal _ _ ν (submeasure_singular_le_part hν hSing) hH

/-- Canonical actual Cantor variation is invariant under absolute value. -/
theorem actualCantorMass_absolute_eq {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:Integrable u volume)
    (G:PolarGradient univ u) (H:PolarGradient univ (fun y=>|u y|)):
    haveI:IsFiniteMeasure G.mass:=⟨G.finite⟩
    haveI:IsFiniteMeasure H.mass:=⟨H.finite⟩
    actualCantorMass G.mass n=actualCantorMass H.mass n:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let S:=strongContinuityLocus u
  have he:=absolute_mass_eq_strongLocus hu G H
  apply le_antisymm
  · apply actualCantorMass_maximal H.mass n _ ?_ (actualCantorMass_singular G.mass n) (actualCantorMass_null G.mass n)
    let ν:=actualCantorMass G.mass n
    have hAe:∀ᵐ x ∂ν,x∈S:=actualBV_diffuse_strongApprox_ae hu G ν (actualCantorMass_null G.mass n)
    calc
      ν=ν.restrict S:=(Measure.restrict_eq_self_of_ae_mem hAe).symm
      _≤ G.mass.restrict S:=Measure.restrict_mono (le_refl _) (actualCantorMass_le G.mass n)
      _=H.mass.restrict S:=he
      _≤_:=Measure.restrict_le_self
  · apply actualCantorMass_maximal G.mass n _ ?_ (actualCantorMass_singular H.mass n) (actualCantorMass_null H.mass n)
    let ν:=actualCantorMass H.mass n
    have hAe:∀ᵐ x ∂ν,x∈S:=actualBV_diffuse_strongApprox_ae hu G ν (actualCantorMass_null H.mass n)
    calc
      ν=ν.restrict S:=(Measure.restrict_eq_self_of_ae_mem hAe).symm
      _≤ H.mass.restrict S:=Measure.restrict_mono (le_refl _) (actualCantorMass_le H.mass n)
      _=G.mass.restrict S:=he.symm
      _≤_:=Measure.restrict_le_self

end
end R136

end

/-! ## R136.ActualApproxUpper -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- True approximate upper limit, defined by the vanishing density of
superlevel sets (including extended values). -/
def actualApproxUpperRep {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d):EReal :=
  sInf {z:EReal | ∃ t:ℝ,z=(t:EReal) ∧ strongApproxValue (superlevelIndicator u t) x 0}

lemma strongApproxValue_error_domination {d:ℕ} {u w:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) {x:BVSpace d} {L M C:ℝ} (hC:0≤ C)
    (hL:strongApproxValue u x L) (herr:∀y,|w y-M|≤ C*|u y-L|):
    strongApproxValue w x M:=by
  unfold strongApproxValue at *
  have H:Tendsto (fun r=>ENNReal.ofReal C*posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hL)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _=>zero_le) 
  intro r
  change posBallAvg (fun y=>ENNReal.ofReal |w y-M|) x r≤ ENNReal.ofReal C*posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r
  have hm : AEMeasurable (fun y => ENNReal.ofReal |u y-L|) volume := by
    have H : AEMeasurable (fun y => ENNReal.ofReal |(u - (fun _ : BVSpace d => L)) y|) volume :=
      (hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal
    exact H.congr (Eventually.of_forall (fun y => by simp only [Pi.sub_apply]))
  rw [←posAvg_mul_const hm]
  unfold posBallAvg
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro y
  change ENNReal.ofReal |w y-M|≤ ENNReal.ofReal C*ENNReal.ofReal |u y-L|
  rw [←ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (herr y)

lemma strongApprox_superlevel_zero {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L t:ℝ} (hL:strongApproxValue u x L) (ht:L< t):
    strongApproxValue (superlevelIndicator u t) x 0:=by
  apply strongApproxValue_error_domination hu (div_nonneg (by norm_num:0≤(1:ℝ)) (sub_nonneg.mpr ht.le)) hL
  intro y
  unfold superlevelIndicator
  by_cases hy:t< u y
  · simp [hy]
    rw [mul_comm,←div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr ht)]
    simpa [abs_of_pos (by linarith:0< u y-L)] using (by linarith: t-L≤ u y-L)
  · simp [hy]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht.le)) (abs_nonneg _)

lemma strongApprox_superlevel_one {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L t:ℝ} (hL:strongApproxValue u x L) (ht:t< L):
    strongApproxValue (superlevelIndicator u t) x 1:=by
  apply strongApproxValue_error_domination hu (div_nonneg (by norm_num:0≤(1:ℝ)) (sub_nonneg.mpr ht.le)) hL
  intro y
  unfold superlevelIndicator
  by_cases hy:t< u y
  · simp [hy]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht.le)) (abs_nonneg _)
  · simp [hy]
    rw [mul_comm,←div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr ht)]
    simpa [abs_of_neg (by linarith: u y-L<0)] using (by linarith:L-t≤-(u y-L))

theorem actualApproxUpper_eq_strong {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue u x L):actualApproxUpperRep u x=(L:EReal):=by
  unfold actualApproxUpperRep
  apply le_antisymm
  · by_contra! HH
    obtain ⟨t,hLt,hh⟩:=EReal.exists_between_coe_real HH
    have hT:L< t:=EReal.coe_lt_coe_iff.mp hLt
    exact (not_lt_of_ge (sInf_le (show (t:EReal)∈{z:EReal|∃ v:ℝ,z=(v:EReal) ∧ strongApproxValue (superlevelIndicator u v) x 0}
      from ⟨t,rfl,strongApprox_superlevel_zero hu hL hT⟩))) hh
  · apply le_sInf
    rintro _ ⟨t,rfl,hzero⟩
    rw [EReal.coe_le_coe_iff]
    by_contra! ht
    have hone:=strongApprox_superlevel_one hu hL ht
    have H:=strongApproxValue_order (superlevelIndicator_locallyIntegrable hu t) (fun _=>le_rfl) hone hzero
    norm_num at H
end
end R136

end

/-! ## R136.ActualR136TheoremOne -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- Theorem 1.1, Cantor Contact and Maximal Functions of BV Data.
All dimensions d=n+1, all positive apertures, all actual real integrable
BV inputs; uniform quantitative dyadic detachment and strict contact
for the canonical diffuse singular variation. The BV decomposition's
remaining classical jump identification is separate. -/
theorem actual_R136_theorem_1_1 {n:ℕ} (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace (n+1)→ℝ),Integrable u volume→
      ∀ (G:PolarGradient univ u),
      haveI:IsFiniteMeasure G.mass:=⟨G.finite⟩
      ∃ H:PolarGradient univ (fun y=>|u y|),
        haveI:IsFiniteMeasure H.mass:=⟨H.finite⟩
        (∀ᵐ x ∂(actualACMass H.mass+actualCantorMass H.mass n),
        (η:EReal) ≤ limsup (fun k:ℕ=>(((apertureAvg α (fun y=>|u y|) (dyadicRadius k) x-
          actualPreciseRep (fun y=>|u y|) x)/
          ((dyadicRadius k/(dyadicRadius k)^(n+1))*(H.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop) ∧
        (∀ᵐ x ∂actualCantorMass G.mass n,
         actualApproxUpperRep (fun y=>|u y|) x < (posMax α (fun y=>ENNReal.ofReal |u y|) x:EReal)):=by
  obtain ⟨η,hη,HH⟩:=actual_diffuse_detachment_limsup (n:=n) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨H,_⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  refine ⟨H,?_,?_⟩
  · exact HH _ hu.abs H _ _ (actualACMass_le _) (actualCantorMass_le _ _) (actualACMass_ac _) (actualCantorMass_null _ _)
  · let ν:=actualCantorMass G.mass n
    have hs:=actual_diffuse_absolute_strict_contact α hα hu G ν (actualCantorMass_le _ _) (actualCantorMass_null _ _)
    filter_upwards [hs,actualBV_diffuse_strongApprox_ae hu G ν (actualCantorMass_null _ _)] with x hx hS
    obtain ⟨L,hL⟩:=hS
    rw [strongApproxValue_eq_preciseRep hu x hL] at hx
    rw [actualApproxUpper_eq_strong hu.abs.locallyIntegrable (strongApproxValue_abs hL)]
    have HH:((ENNReal.ofReal |L|:ℝ≥0∞):EReal)<(posMax α (fun y=>ENNReal.ofReal |u y|) x:EReal):=by exact_mod_cast hx
    simpa only [EReal.coe_ennreal_ofReal,max_eq_left (abs_nonneg L)] using HH

end
end R136

end

/-! ## R136.BVRestriction -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real Function
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 600000

/-- Restrict the actual distributional gradient to an open subregion. The
support condition is applied to the actual test function, not an abstract
variation operator. -/
def restrictPolar {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ} (G:PolarGradient D u)
    (A:Set (BVSpace d)) (hA:MeasurableSet A) (hAD:A⊆D):PolarGradient A u where
  mass:=G.mass.restrict A
  finite:=(Measure.restrict_le_self (s:=A) (μ:=G.mass) univ).trans_lt G.finite
  supported:=by rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]
  polar:=G.polar
  polar_measurable:=G.polar_measurable
  polar_unit:=ae_restrict_of_ae G.polar_unit
  ibp:=by
    intro φ hφ hK hsupp v
    rw [G.ibp φ hφ hK (hsupp.trans hAD) v,←integral_indicator hA]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hφ0:φ x=0:=by
        by_contra h
        exact hx (hsupp (subset_closure (mem_support.mpr h)))
      change φ x*@inner ℝ _ _ (G.polar x) v=0
      rw [hφ0,zero_mul]

lemma restrictPolar_mass_eq {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (A:Set (BVSpace d)) (hA:MeasurableSet A) (hAD:A⊆D) (B:Set (BVSpace d))
    (hB:MeasurableSet B):
    (restrictPolar G A hA hAD).mass B=G.mass (B∩A) :=
  Measure.restrict_apply hB

lemma actualBVOn_of_actualBV {d:ℕ} {u:BVSpace d→ℝ} (h:ActualBV u)
    (D:Set (BVSpace d)) (hD:MeasurableSet D):ActualBVOn D u := by
  obtain ⟨hu,⟨G⟩⟩:=h
  exact ⟨hu.locallyIntegrable.locallyIntegrableOn D,⟨restrictPolar G D hD (subset_univ _)⟩⟩

/-- For concrete polar gradients the size of a directional test action is
bounded by the actual mass times the supremum of the test and direction norm. -/
lemma distribution_test_mass_bound {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (hS:tsupport φ⊆D) {B:ℝ} (hB:0≤ B) (hb:∀ x,‖φ x‖≤ B)
    (v:BVSpace d):
    |∫ x,u x*fderiv ℝ φ x v ∂volume|≤ B*‖v‖*(G.mass univ).toReal := by
  have h:=G.ibp φ hφ hK hS v
  rw [← abs_neg, h,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have he:(∫ _x:BVSpace d,B*‖v‖ ∂G.mass)=B*‖v‖*(G.mass univ).toReal:=by rw [integral_const,smul_eq_mul,Measure.real_def,mul_comm]
  rw [← he]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (integrable_const _)
  filter_upwards [G.polar_unit] with x hx
  rw [norm_mul]
  have H:=abs_real_inner_le_norm (G.polar x) v
  rw [hx,one_mul,←Real.norm_eq_abs] at H
  exact mul_le_mul (hb x) H (norm_nonneg _) hB

end
end R136

end

/-! ## R136.BVCutoffPolar -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma compact_cutoff_integrable {d:ℕ} {u φ:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (hφ:Continuous φ) (hK:HasCompactSupport φ):Integrable (fun x=>φ x*u x) volume:=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  apply (integrableOn_iff_integrable_of_support_subset (s:=tsupport φ) ?_).mp
  · exact (hu.integrableOn_isCompact hK).bdd_mul (c:=B) hφ.aestronglyMeasurable.restrict (Filter.Eventually.of_forall (hB))
  · intro x hx
    exact subset_tsupport _ (show φ x≠0 by
      intro hz
      exact hx (by simp [hz]))

/-- True global finite variation for a compact smooth cutoff of any locally
integrable function with an actual finite distributional gradient. -/
theorem actualBV_compact_cutoff {d:ℕ} {u φ:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ):∃ H:PolarGradient univ (fun x=>φ x*u x),True:=by
  let w:=fun x=>φ x*u x
  have hw:Integrable w volume:=compact_cutoff_integrable hu hφ.continuous hK
  obtain ⟨A,hA⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hA0:0≤ A:=(norm_nonneg (φ 0)).trans (hA 0)
  let D (i:Fin d):ℝ:=∫ x,|u x*fderiv ℝ φ x (EuclideanSpace.single i 1)|
  let C (i:Fin d):ℝ:=A*(G.mass univ).toReal+D i
  have hD (i:Fin d):0≤ D i:=integral_nonneg fun _=>abs_nonneg _
  obtain ⟨H,_⟩:=actualGradient_of_sup_actions w hw.locallyIntegrable C
    (fun i=>add_nonneg (mul_nonneg hA0 ENNReal.toReal_nonneg) (hD i)) (by
      intro i ψ B hB hBound
      let v:=EuclideanSpace.single i (1:ℝ)
      have hv:‖v‖=1:=by simp [v]
      let h:=fun x:BVSpace d=>φ x*ψ.1 x
      have hh:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) h:=hφ.mul ψ.2.1
      have hhK:HasCompactSupport h:=hK.mul_right
      have hprod:∀ x,fderiv ℝ h x v=φ x*fderiv ℝ ψ.1 x v+ψ.1 x*fderiv ℝ φ x v:=by
        intro x
        unfold h
        rw [fderiv_fun_mul (hφ.differentiable (by norm_num) x) (ψ.2.1.differentiable (by norm_num) x)]
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      have hI:Integrable (fun x=>w x*fderiv ℝ ψ.1 x v) volume:=
        local_test_product_integrable hw.locallyIntegrable ψ.1 (ψ.2.1.of_le (by norm_num)) ψ.2.2 v
      have hJ:Integrable (fun x=>u x*fderiv ℝ φ x v) volume:=
        local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v
      have hJ':Integrable (fun x=>ψ.1 x*(u x*fderiv ℝ φ x v)) volume:=
        hJ.bdd_mul (c:=B) ψ.2.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (fun x=>by simpa [Real.norm_eq_abs] using hBound x))
      have hE: (∫ x,u x*fderiv ℝ h x v)=(∫ x,w x*fderiv ℝ ψ.1 x v)+(∫ x,ψ.1 x*(u x*fderiv ℝ φ x v)):=by
        rw [←integral_add hI hJ']
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        change u x*fderiv ℝ h x v=w x*fderiv ℝ ψ.1 x v+ψ.1 x*(u x*fderiv ℝ φ x v)
        rw [hprod]
        unfold w
        ring
      have hT:=distribution_test_mass_bound G h hh hhK (subset_univ _) (B:=A*B) (mul_nonneg hA0 hB)
        (fun x=>by rw [show h x=φ x*ψ.1 x by rfl,norm_mul];exact mul_le_mul (hA x) (by simpa only [Real.norm_eq_abs] using hBound x) (norm_nonneg _) hA0) v
      rw [hv,mul_one,hE] at hT
      have hJbound:|∫ x,ψ.1 x*(u x*fderiv ℝ φ x v)|≤ B*D i:=by
        calc
          _≤∫ x,‖ψ.1 x*(u x*fderiv ℝ φ x v)‖:=by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x=>ψ.1 x*(u x*fderiv ℝ φ x v))
          _≤∫ x,B*|u x*fderiv ℝ φ x v|:=by
            apply integral_mono hJ'.norm (hJ.abs.const_mul B)
            intro x
            change ‖ψ.1 x*(u x*fderiv ℝ φ x v)‖≤ B*|u x*fderiv ℝ φ x v|
            rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hBound x) (abs_nonneg _)
          _=B*D i:=integral_const_mul _ _
      change |-(∫ x,w x*fderiv ℝ ψ.1 x v)|≤ C i*B
      rw [abs_neg]
      let X:ℝ:=∫ x,w x*fderiv ℝ ψ.1 x v
      let Y:ℝ:=∫ x,ψ.1 x*(u x*fderiv ℝ φ x v)
      change |X|≤ C i*B
      have hXY:|X|≤|X+Y|+|Y|:=by
        calc
          _=|(X+Y)-Y|:=by rw [add_sub_cancel_right]
          _≤|X+Y|+|Y|:=abs_sub _ _
      unfold C
      nlinarith [hT,hJbound])
  exact ⟨H,trivial⟩

lemma strongApproxValue_of_eventuallyEq {d:ℕ} {u w:BVSpace d→ℝ}
    {x:BVSpace d} {L:ℝ} (he:u=ᶠ[𝓝 x]w)
    (hL:strongApproxValue u x L):strongApproxValue w x L:=by
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp he
  unfold strongApproxValue at *
  apply hL.congr'
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  unfold posBallAvg
  congr 1
  apply setLIntegral_congr_fun measurableSet_ball
  intro y hy
  change ENNReal.ofReal |u y-L| = ENNReal.ofReal |w y-L|
  rw [hE (ball_subset_ball hr.2.le hy)]

theorem actualBV_diffuse_local_strongApprox_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hH:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,∃ L:ℝ,strongApproxValue u x L:=by
  have HA(k:ℕ):∀ᵐ x ∂ν,x∈ball (0:BVSpace (n+1)) (k+1:ℝ)→∃ L:ℝ,strongApproxValue u x L:=by
    obtain ⟨φ,hφ,hK,_,_,hOne⟩:=compact_smooth_cutoff
      (isCompact_closedBall (0:BVSpace (n+1)) ((k:ℝ)+1)) isOpen_univ (subset_univ _)
    obtain ⟨H,_⟩:=actualBV_compact_cutoff hu G hφ hK
    have hI:=compact_cutoff_integrable hu hφ.continuous hK
    filter_upwards [actualBV_diffuse_strongApprox_ae hI H ν hH] with x hx hxB
    obtain ⟨L,hL⟩:=hx
    refine ⟨L,strongApproxValue_of_eventuallyEq ?_ hL⟩
    filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
    change φ y*u y=u y
    rw [hOne y (ball_subset_closedBall hy),one_mul]
  have H:=ae_all_iff.mpr HA
  filter_upwards [H] with x hx
  obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖ 
  exact hx k (by simp only [mem_ball,dist_zero_right];linarith)

end
end R136

end

/-! ## R136.BVLocalStrongLocus -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma strongContinuityLocus_local_measurable {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume):MeasurableSet (strongContinuityLocus u):=by
  have hΦ(k:ℕ):∃φ:BVSpace d→ℝ,ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ ∧
      HasCompactSupport φ ∧ ∀ x∈closedBall (0:BVSpace d) ((k:ℝ)+1),φ x=1:=by
    obtain ⟨φ,hφ,hK,_,_,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace d) ((k:ℝ)+1))
      isOpen_univ (subset_univ _)
    exact ⟨φ,hφ,hK,hOne⟩
  choose Φ hΦdiff hΦK hΦOne using hΦ
  let w(k:ℕ):BVSpace d→ℝ:=fun y=>Φ k y*u y
  have hW(k:ℕ):Integrable (w k) volume:=compact_cutoff_integrable hu (hΦdiff k).continuous (hΦK k)
  have hEq:strongContinuityLocus u=⋃k:ℕ,ball (0:BVSpace d) ((k:ℝ)+1)∩strongContinuityLocus (w k):=by
    ext x
    constructor
    · rintro ⟨L,hL⟩
      obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖
      have hx:x∈ball (0:BVSpace d) ((k:ℝ)+1):=by simp only [mem_ball,dist_zero_right];linarith
      refine mem_iUnion.mpr ⟨k,hx,L,strongApproxValue_of_eventuallyEq ?_ hL⟩
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      change u y=Φ k y*u y
      rw [hΦOne k y (ball_subset_closedBall hy),one_mul]
    · intro hx
      obtain ⟨k,hk, L,hL⟩:=mem_iUnion.mp hx
      refine ⟨L,strongApproxValue_of_eventuallyEq ?_ hL⟩
      filter_upwards [isOpen_ball.mem_nhds hk] with y hy
      change Φ k y*u y=u y
      rw [hΦOne k y (ball_subset_closedBall hy),one_mul]
  rw [hEq]
  exact MeasurableSet.iUnion (fun k=>measurableSet_ball.inter (strongContinuityLocus_measurable (hW k)))

end
end R136

end

/-! ## R136.StepVolume -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

lemma step_cap_volume {d:ℕ} (x y e:X d) {r:ℝ} (hr:0< r):
    volume (ball y r∩highHalf x e)=ENNReal.ofReal (r^d)*volume (capSet (@inner ℝ _ _ (y-x) e/r) e) := by
  have H:=affine_preimage_volume y r hr (ball y r∩highHalf x e)
  rw [step_cap_preimage x y e hr] at H
  have hN:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have hT:ENNReal.ofReal (r^d)≠⊤:=ENNReal.ofReal_ne_top
  nth_rw 1 [←one_mul (volume (ball y r∩highHalf x e)),←ENNReal.mul_inv_cancel hN hT,mul_assoc]
  exact congrArg (fun q:ℝ≥0∞=>ENNReal.ofReal (r^d)*q) H.symm

end
end R136

end

/-! ## R136.ActualStep -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

theorem step_ball_average {d:ℕ} [Nonempty (Fin d)] (a b:ℝ≥0∞) (x y e:X d)
    {r:ℝ} (hr:0< r):
    posBallAvg (stepData a b x e) y r =
      a+(b-a)*capRate (@inner ℝ _ _ (y-x) e/r) e := by
  have hB0:volume (ball y r)≠0:=(measure_ball_pos volume y hr).ne'
  have hBt:volume (ball y r)≠⊤:=measure_ball_lt_top.ne
  have hR:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  unfold posBallAvg stepData
  rw [lintegral_add_left measurable_const,lintegral_const_mul _ (measurable_const.indicator (measurableSet_highHalf x e)),
    setLIntegral_const,lintegral_indicator_const (measurableSet_highHalf x e),Measure.restrict_apply (measurableSet_highHalf x e),inter_comm,ENNReal.add_div,
    ENNReal.mul_div_cancel_right hB0 hBt]
  -- cancellation after splitting the quotient into two nonnegative terms
  rw [mul_div_assoc,step_cap_volume x y e hr,volume_ball_scale y hr,one_mul,ENNReal.mul_div_mul_left _ _ hR ENNReal.ofReal_ne_top,capRate]

lemma step_average_low_bound {d:ℕ} [Nonempty (Fin d)] {α:ℝ}
    (a b:ℝ≥0∞) (x y z e:X d) (he:‖e‖=1) {r:ℝ} (hr:0< r)
    (hxy:@inner ℝ _ _ (y-x) e≤0) (hzy:dist z y≤α*r):
    posBallAvg (stepData a b x e) z r≤ a+(b-a)*capRate α e := by
  rw [step_ball_average a b x z e hr]
  apply add_le_add_right
  apply mul_le_mul_right
  apply capRate_mono
  apply (div_le_iff₀ hr).mpr
  rw [show z-x=(z-y)+(y-x) by abel,inner_add_left]
  have H:=real_inner_le_norm (z-y) e
  rw [he,mul_one,←dist_eq_norm] at H
  linarith

lemma step_average_exact_shift {d:ℕ} [Nonempty (Fin d)] (a b:ℝ≥0∞)
    (x e:X d) (he:‖e‖=1) {r α:ℝ} (hr:0< r):
    posBallAvg (stepData a b x e) (x+(α*r)•e) r=a+(b-a)*capRate α e := by
  rw [step_ball_average a b x (x+(α*r)•e) e hr,
    show x+(α*r)•e-x=(α*r)•e by abel,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
  congr 2
  field_simp

end
end R136

end

/-! ## R136.ActualMaximalComparison -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

lemma posBallAvg_mono {d:ℕ} {g h:X d→ℝ≥0∞} (x:X d) (r:ℝ) (hh:g≤ h):
    posBallAvg g x r≤ posBallAvg h x r :=
  ENNReal.div_le_div_right (lintegral_mono hh) _

lemma posBallAvg_add {d:ℕ} (g h:X d→ℝ≥0∞) (hg:Measurable g) (x:X d) (r:ℝ):
    posBallAvg (fun z=>g z+h z) x r=posBallAvg g x r+posBallAvg h x r := by
  unfold posBallAvg
  rw [lintegral_add_left hg,ENNReal.add_div]

lemma posBallAvg_dilate_compare {d:ℕ} [Nonempty (Fin d)] (g:X d→ℝ≥0∞)
    {x y:X d} {r s:ℝ} (hr:0< r) (hs:0< s) (hB:ball x r⊆ball y s):
    posBallAvg g x r≤ ENNReal.ofReal ((s/r)^d)*posBallAvg g y s := by
  have Hr:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have Hs:ENNReal.ofReal (s^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hs _)
  have Hc:(volume (ball y s))/(volume (ball x r))=ENNReal.ofReal ((s/r)^d):=by
    rw [volume_ball_scale y hs, volume_ball_scale x hr, mul_comm (ENNReal.ofReal (s^d)),
      mul_comm (ENNReal.ofReal (r^d)),ENNReal.mul_div_mul_left _ _ (unitVolume_pos d).ne' (unitVolume_ne_top d)]
    rw [div_pow,ENNReal.ofReal_div_of_pos (pow_pos hr _)]
  have Hy:volume (ball y s)≠0:=(measure_ball_pos volume y hs).ne'
  have Hyt:volume (ball y s)≠⊤:=measure_ball_lt_top.ne
  calc
    posBallAvg g x r = (∫⁻ z in ball x r,g z)/volume (ball x r) := rfl
    _ ≤ (∫⁻ z in ball y s,g z)/volume (ball x r) :=
        ENNReal.div_le_div_right (lintegral_mono_set hB) _
    _ = (volume (ball y s)/volume (ball x r))*posBallAvg g y s := by
      rw [←posAvg_mul_vol g y hs]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := congrArg (fun q:ℝ≥0∞=>q*posBallAvg g y s) Hc

lemma posApertureAvg_le_centered {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) {r:ℝ} (hr:0< r) (x y:X d) (hxy:dist y x≤α*r):
    posBallAvg g y r≤ ENNReal.ofReal ((1+α)^d)*posMax 0 g x := by
  have hs:0<(1+α)*r:=by positivity
  have hB:ball y r⊆ball x ((1+α)*r):=by
    intro z hz
    have H:=dist_triangle z y x
    change dist z x<(1+α)*r
    nlinarith only [H,hxy,show dist z y< r from hz]
  have H:=posBallAvg_dilate_compare g hr hs hB
  rw [show (1+α)*r/r=1+α by field_simp] at H
  exact H.trans (mul_le_mul_right (posAvg_le_max hs (by simp)) _)

theorem posMax_le_centered {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (x:X d):
    posMax α g x≤ ENNReal.ofReal ((1+α)^d)*posMax 0 g x := by
  unfold posMax posApertureAvg
  apply iSup_le;intro r;apply iSup_le;intro y
  split_ifs with h
  · exact posApertureAvg_le_centered hα g h.1 x y h.2
  · exact bot_le

/-- Uniform large-radius comparison using an enlarged admitting ball at x.
Unlike the original manuscript's BV translation route, this works for every
nonnegative measurable datum and directly preserves the actual supremum. -/
lemma large_radius_control {d:ℕ} [Nonempty (Fin d)] {α t r:ℝ} (hα:0<α) (ht:0< t) (hr:t≤ r)
    (g:X d→ℝ≥0∞) (x y z:X d) (hzy:dist z y≤α*r):
    posBallAvg g z r≤ ENNReal.ofReal ((1+dist y x/(α*t))^d)*posMax α g x := by
  have hr0:0< r:=ht.trans_le hr
  let s:=r+dist y x/α
  have hdist:0≤ dist y x:=dist_nonneg
  have hshift:0≤ dist y x/α:=div_nonneg hdist hα.le
  have hs:0< s:=add_pos_of_pos_of_nonneg hr0 hshift
  have hrs:r≤ s:=le_add_of_nonneg_right hshift
  have hzx:dist z x≤α*s:=by
    calc
      dist z x≤ dist z y+dist y x:=dist_triangle _ _ _
      _≤α*r+dist y x:=add_le_add_left hzy _
      _=α*s:=by unfold s;field_simp [hα.ne'] <;> ring
  have H:=posBallAvg_dilate_compare g hr0 hs (ball_subset_ball hrs (x:=z))
  have hS:s/r≤1+dist y x/(α*t):=by
    calc
      s/r=1+(dist y x/α)/r:=by unfold s;rw [add_div,div_self hr0.ne']
      _≤1+(dist y x/α)/t:=add_le_add_right (div_le_div_of_nonneg_left hshift ht hr) _
      _=_:=by ring
  refine H.trans (mul_le_mul (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hS _))
      (posAvg_le_max hs hzx) (zero_le) (zero_le))

end
end R136

end

/-! ## R136.StepTraceCore -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- The actual L¹ error of a nonnegative datum from the prescribed two-trace
half-space step, with finite values a≤ b. This encodes exactly the local
approximate jump model, not a conclusion about maximal traces. -/
def stepError {d:ℕ} (g:X d→ℝ) (a b:ℝ) (x e:X d) (y:X d):ℝ≥0∞:=
  ENNReal.ofReal |g y-(if y∈highHalf x e then b else a)|

lemma stepError_measurable {d:ℕ} {g:X d→ℝ} (hg:Measurable g) (a b:ℝ) (x e:X d):
    Measurable (stepError g a b x e):=by
  unfold stepError
  exact (hg.sub (measurable_const.ite (measurableSet_highHalf x e) measurable_const)).abs.ennreal_ofReal

lemma stepData_eq_ofReal {d:ℕ} {a b:ℝ} (ha:0≤ a) (hab:a≤ b) (x e y:X d):
    stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e y=
    ENNReal.ofReal (if y∈highHalf x e then b else a) := by
  unfold stepData
  by_cases hy:y∈highHalf x e
  · rw [if_pos hy,indicator_of_mem hy,mul_one,add_tsub_cancel_of_le (ENNReal.ofReal_le_ofReal hab)]
  · rw [if_neg hy,indicator_of_notMem hy,mul_zero,add_zero]

lemma data_le_step_add_error {d:ℕ} {g:X d→ℝ} {a b:ℝ} (ha:0≤ a) (hab:a≤ b) (x e:X d) (y:X d):
    ENNReal.ofReal (g y)≤ stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e y+stepError g a b x e y := by
  rw [stepData_eq_ofReal ha hab,stepError,
    ← ENNReal.ofReal_add (by split_ifs <;> linarith) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  linarith [le_abs_self (g y-(if y∈highHalf x e then b else a))]

lemma step_le_data_add_error {d:ℕ} {g:X d→ℝ} (hn:∀ y,0≤ g y) {a b:ℝ} (ha:0≤ a) (hab:a≤ b) (x e:X d) (y:X d):
    stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e y≤ ENNReal.ofReal (g y)+stepError g a b x e y := by
  rw [stepData_eq_ofReal ha hab,stepError,← ENNReal.ofReal_add (hn y) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  linarith [neg_le_abs (g y-(if y∈highHalf x e then b else a))]

lemma stepError_scaling_tends {d:ℕ} {err:X d→ℝ≥0∞} {x:X d}
    (hE:Tendsto (fun r:ℝ=>posBallAvg err x r) (𝓝[>] 0) (𝓝 0)) {K:ℝ} (hK:0< K):
    Tendsto (fun r:ℝ=>posBallAvg err x (K*r)) (𝓝[>] 0) (𝓝 0) := by
  have hS:Tendsto (fun r:ℝ=>K*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc:ContinuousAt (fun r:ℝ=>K*r) 0:=continuousAt_const.mul continuousAt_id
      simpa using hc.continuousWithinAt.tendsto
    · have he:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r:=self_mem_nhdsWithin
      exact he.mono fun _ hr=>mul_pos hK hr
  exact hE.comp hS

lemma posBallAvg_shifted_error {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (err:X d→ℝ≥0∞)
    (x y:X d) {r:ℝ} (hr:0< r) (hxy:dist y x≤α*r):
    posBallAvg err y r≤ ENNReal.ofReal ((1+α)^d)*posBallAvg err x ((1+α)*r) := by
  have hs:0<(1+α)*r:=by positivity
  have hB:ball y r⊆ball x ((1+α)*r):=by
    intro z hz
    have H:=dist_triangle z y x
    change dist z x<(1+α)*r
    nlinarith only [H,hxy,show dist z y< r from hz]
  have H:=posBallAvg_dilate_compare err hr hs hB
  rwa [show (1+α)*r/r=1+α by field_simp] at H

/-- At any genuine L¹ approximate step point the actual full-radius maximal
value is at least a+(b−a) p_alpha. All centers and all radii are retained. -/
theorem step_model_contact_lower {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0≤α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hn:∀ y,0≤ g y) (x e:X d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    ENNReal.ofReal a+(ENNReal.ofReal b-ENNReal.ofReal a)*capRate α e
      ≤ posMax α (fun y=>ENNReal.ofReal (g y)) x := by
  let L:=ENNReal.ofReal a+(ENNReal.ofReal b-ENNReal.ofReal a)*capRate α e
  let U:=posMax α (fun y=>ENNReal.ofReal (g y)) x
  let E:=stepError g a b x e
  let K:=ENNReal.ofReal ((1+α)^d)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hEt:Tendsto (fun r:ℝ=>K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    have H:=(ENNReal.continuous_const_mul hKt).continuousAt.tendsto.comp
      (stepError_scaling_tends hE (by positivity:0<1+α))
    simpa [Function.comp_def] using H
  have hT:Tendsto (fun r:ℝ=>U+K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 U) :=by
    simpa using tendsto_const_nhds.add hEt
  apply ge_of_tendsto hT
  have hpos:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r:=self_mem_nhdsWithin
  filter_upwards [hpos] with r hr
  let y:=x+(α*r)•e
  have hxy:dist y x≤α*r:=by
    unfold y
    rw [dist_eq_norm,show x+(α*r)•e-x=(α*r)•e by abel,norm_smul,Real.norm_of_nonneg (mul_nonneg hα hr.le),he,mul_one]
  calc
    L=posBallAvg (stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e) y r :=
      (step_average_exact_shift _ _ x e he hr).symm
    _≤ posBallAvg (fun z=>ENNReal.ofReal (g z)+E z) y r:=
      posBallAvg_mono y r (step_le_data_add_error hn ha hab x e)
    _=posBallAvg (fun z=>ENNReal.ofReal (g z)) y r+posBallAvg E y r:=
      posBallAvg_add _ _ hg.ennreal_ofReal y r
    _≤ U+K*posBallAvg E x ((1+α)*r):=
      add_le_add (posAvg_le_max hr hxy) (posBallAvg_shifted_error hα E x y hr hxy)

end
end R136

end

/-! ## R136.StepTraceFinite -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

lemma step_average_global_bound {d:ℕ} [Nonempty (Fin d)] {a b:ℝ≥0∞} (hab:a≤ b)
    (x y e:X d) {r:ℝ} (hr:0< r):
    posBallAvg (stepData a b x e) y r≤ b := by
  rw [step_ball_average a b x y e hr]
  calc
    a+(b-a)*capRate (@inner ℝ _ _ (y-x) e/r) e ≤ a+(b-a)*1 :=
      add_le_add_right (mul_le_mul_right (capRate_le_one _ _) _) _
    _ = b :=by rw [mul_one,add_tsub_cancel_of_le hab]

theorem step_model_finite_value {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0≤α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤ g y) (x e:X d)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤ := by
  let E:=stepError g a b x e
  let K:=ENNReal.ofReal ((1+α)^d)
  let P:=stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hE':Tendsto (fun r:ℝ=>K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    have H:=(ENNReal.continuous_const_mul hKt).continuousAt.tendsto.comp (stepError_scaling_tends hE (by positivity:0<1+α))
    simpa [Function.comp_def] using H
  obtain ⟨t,ht0,ht⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hE'.eventually (Iio_mem_nhds (by norm_num: (0:ℝ≥0∞)<1)))
  let B:=max (ENNReal.ofReal b+1) ((∫⁻ y,ENNReal.ofReal (g y))/(volume (ball x t)))
  have hG:(∫⁻ y,ENNReal.ofReal (g y))≠⊤ :=by
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  have hB:B≠⊤:=by
    unfold B
    exact max_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,by simp⟩)
      (ENNReal.div_ne_top hG (measure_ball_pos volume x ht0).ne')
  apply ne_top_of_le_ne_top (b:=B) hB
  unfold posMax posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with hy
  · by_cases hr:r< t
    · have hker:K*posBallAvg E x ((1+α)*r)<1:=ht ⟨hy.1,hr⟩
      calc
        posBallAvg (fun y=>ENNReal.ofReal (g y)) y r≤ posBallAvg (fun y=>P y+E y) y r:=
          posBallAvg_mono y r (data_le_step_add_error ha hab x e)
        _ = posBallAvg P y r+posBallAvg E y r:=posBallAvg_add _ _ (stepData_measurable _ _ x e) y r
        _≤ ENNReal.ofReal b+1:=add_le_add (step_average_global_bound (ENNReal.ofReal_le_ofReal hab) x y e hy.1)
          ((posBallAvg_shifted_error hα E x y hy.1 hy.2).trans hker.le)
        _≤ B:=le_max_left _ _
    · have hr':t≤ r:=le_of_not_gt hr
      unfold posBallAvg
      apply le_trans _ (le_max_right _ _)
      apply ENNReal.div_le_div
      · exact lintegral_mono' Measure.restrict_le_self le_rfl
      · rw [volume_ball_scale x ht0,volume_ball_scale y hy.1]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht0.le hr' _)) _
  · exact bot_le

end
end R136

end

/-! ## R136.ActualWeakAperture -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem aperture_weak_11 {d:ℕ} (hd:0< d) {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤) {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤):
    volume {x:X d|c< posMax α g x}≤
      ENNReal.ofReal ((1+α)^d)*(3:ℝ≥0∞)^d*(∫⁻ z,g z)/c := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let K:=ENNReal.ofReal ((1+α)^d)
  have hk:0< K:=ENNReal.ofReal_pos.mpr (by positivity)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hdiv:0< c/K:=ENNReal.div_pos hc.ne' hKt
  have hdivt:c/K≠⊤:=ENNReal.div_ne_top hct hk.ne'
  have hsub:{x:X d|c< posMax α g x}⊆{x:X d|c/K< posMax 0 g x}:=by
    intro x hx
    have H:=hx.trans_le (posMax_le_centered hα g x)
    change c/K< posMax 0 g x
    exact (ENNReal.div_lt_iff (Or.inl hk.ne') (Or.inl hKt)).mpr (by simpa [mul_comm,K] using H)
  calc
    _ ≤ volume {x:X d|c/K< posMax 0 g x}:=measure_mono hsub
    _ ≤ (3:ℝ≥0∞)^d*(∫⁻ z,g z)/(c/K):=centered_weak_11 hd g hg hdiv hdivt
    _ = _ :=by
      have hInv:(c/K)⁻¹=c⁻¹*K:=by
        rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hc.ne') (Or.inl hct),inv_inv]
      change (3:ℝ≥0∞)^d*(∫⁻ z,g z)/(c/K)=K*3^d*(∫⁻ z,g z)/c
      rw [div_eq_mul_inv,hInv,div_eq_mul_inv]
      ac_rfl

theorem apertureMax_ae_finite {d:ℕ} (hd:0< d) {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤):
    ∀ᵐ x ∂volume,posMax α g x≠⊤ := by
  let S:Set (X d):={x|posMax α g x=⊤}
  let C:=ENNReal.ofReal ((1+α)^d)*(3:ℝ≥0∞)^d*(∫⁻ z,g z)
  have hCt:C≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hg
  have H(n:ℕ):volume S*(n:ℝ≥0∞)≤ C := by
    by_cases hn:n=0
    · simp [hn]
    have hn':0<(n:ℝ≥0∞):=by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have H:=aperture_weak_11 hd hα g hg hn' (by simp:(n:ℝ≥0∞)≠⊤)
    have hsub:S⊆{x:X d|(n:ℝ≥0∞)< posMax α g x}:=by
      intro x hx
      change posMax α g x=⊤ at hx
      change (n:ℝ≥0∞)< posMax α g x
      rw [hx]
      simp
    exact (ENNReal.le_div_iff_mul_le (Or.inl hn'.ne') (Or.inl (by simp))).mp ((measure_mono hsub).trans H)
  have hh:volume S*⊤≤ C := by
    rw [←ENNReal.iSup_natCast,ENNReal.mul_iSup]
    exact iSup_le H
  have hz:volume S=0 := by
    by_contra hne
    rw [ENNReal.mul_top hne] at hh
    exact hCt (top_le_iff.mp hh)
  rw [ae_iff]
  simpa [S] using hz

end
end R136

end

/-! ## R136.StepTraceUpper -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def upperTraceBound {d:ℕ} (U b:ℝ≥0∞) (x e y:X d):ℝ≥0∞:=
  if y∈highHalf x e then max U b else U

lemma upperTraceBound_ge {d:ℕ} (U b:ℝ≥0∞) (x e y:X d):
    U≤ upperTraceBound U b x e y := by unfold upperTraceBound;split_ifs <;> simp

lemma step_average_le_traceBound {d:ℕ} [Nonempty (Fin d)] {α:ℝ} {a b U:ℝ≥0∞} (hab:a≤ b)
    (x y z e:X d) (he:‖e‖=1) {s:ℝ} (hs:0< s) (hzy:dist z y≤α*s)
    (hU:a+(b-a)*capRate α e≤ U):
    posBallAvg (stepData a b x e) z s≤ upperTraceBound U b x e y := by
  unfold upperTraceBound
  split_ifs with hh
  · exact (step_average_global_bound hab x z e hs).trans (le_max_right _ _)
  · have hh':@inner ℝ _ _ (y-x) e≤0:=le_of_not_gt hh
    exact (step_average_low_bound a b x y z e he hs hh' hzy).trans hU

lemma posAvg_intermediate_error {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (E:X d→ℝ≥0∞)
    (x y z:X d) {r s:ℝ} (hr:0< r) (hrs:r≤ s) (hxy:dist y x< r) (hzy:dist z y≤α*s):
    posBallAvg E z s≤ ENNReal.ofReal ((2+α)^d)*posBallAvg E x ((2+α)*s) := by
  have hs:0< s:=hr.trans_le hrs
  have hc:0<(2+α)*s:=by positivity
  have hB:ball z s⊆ball x ((2+α)*s):=by
    intro q hq
    change dist q x<(2+α)*s
    have H:=dist_triangle q z x
    have J:=dist_triangle z y x
    nlinarith only [H,J,hxy,hzy,hrs,show dist q z< s from hq]
  have H:=posBallAvg_dilate_compare E hs hc hB
  rwa [show (2+α)*s/s=2+α by field_simp] at H

def localError {d:ℕ} (E:X d→ℝ≥0∞) (x:X d) (α r:ℝ):X d→ℝ≥0∞:=
  (ball x ((2+α)*r)).indicator E

lemma posAvg_small_error {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (E:X d→ℝ≥0∞)
    (x y z:X d) {r s:ℝ} (hs:0< s) (hsr:s< r) (hxy:dist y x< r) (hzy:dist z y≤α*s):
    posBallAvg E z s≤ ENNReal.ofReal ((1+α)^d)*posMax 0 (localError E x α r) y := by
  have hB:ball z s⊆ball x ((2+α)*r):=by
    intro q hq
    have H:=dist_triangle q z x
    have J:=dist_triangle z y x
    change dist q x<(2+α)*r
    nlinarith only [H,J,hxy,hzy,hsr,show dist q z< s from hq,mul_le_mul_of_nonneg_left hsr.le hα]
  have hE:posBallAvg E z s=posBallAvg (localError E x α r) z s:=by
    unfold posBallAvg
    congr 1
    apply setLIntegral_congr_fun measurableSet_ball
    exact fun q hq=>(indicator_of_mem (hB hq) E).symm
  rw [hE]
  exact posApertureAvg_le_centered hα _ hs y z hzy

lemma stepError_lintegral_local_finite {d:ℕ} {g:X d→ℝ} (hi:Integrable g volume) (hn:∀ y,0≤ g y)
    {a b:ℝ} (ha:0≤ a) (hab:a≤ b) (x e:X d) (α r:ℝ):
    (∫⁻ y,localError (stepError g a b x e) x α r y)≠⊤ := by
  unfold localError
  rw [lintegral_indicator measurableSet_ball]
  have hG:(∫⁻ y,ENNReal.ofReal (g y))≠⊤:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  have hpt(y:X d):stepError g a b x e y≤ ENNReal.ofReal b+ENNReal.ofReal (g y):=by
    unfold stepError
    rw [←ENNReal.ofReal_add (ha.trans hab) (hn y)]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    split_ifs <;> constructor <;> linarith only [hn y,ha,hab]
  have hI:∫⁻ y in ball x ((2+α)*r),ENNReal.ofReal b+ENNReal.ofReal (g y) =
      ENNReal.ofReal b*volume (ball x ((2+α)*r))+(∫⁻ y in ball x ((2+α)*r),ENNReal.ofReal (g y)) := by
    rw [lintegral_add_left measurable_const,setLIntegral_const]
  refine ne_top_of_le_ne_top (b:=ENNReal.ofReal b*volume (ball x ((2+α)*r))+(∫⁻ y,ENNReal.ofReal (g y))) ?_ ?_
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne,hG⟩
  · exact (lintegral_mono hpt).trans (hI.trans_le (add_le_add_right (lintegral_mono' Measure.restrict_le_self le_rfl) _))

theorem step_upper_bad_subset {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0<α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤ g y)
    (x e:X d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {η:ℝ≥0∞} (hη:0<η) :
    ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),
      {y:X d|y∈ball x r ∧
        upperTraceBound (posMax α (fun z=>ENNReal.ofReal (g z)) x) (ENNReal.ofReal b) x e y+η
        < posMax α (fun z=>ENNReal.ofReal (g z)) y} ⊆
      {y:X d|η< ENNReal.ofReal ((1+α)^d)*posMax 0 (localError (stepError g a b x e) x α r) y} := by
  let G:=fun z:X d=>ENNReal.ofReal (g z)
  let U:=posMax α G x
  let B:=fun y:X d=>upperTraceBound U (ENNReal.ofReal b) x e y
  let E:=stepError g a b x e
  let P:=stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e
  let K:=ENNReal.ofReal ((2+α)^d)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hL:=step_model_contact_lower hα.le ha hab hg hn x e he hE
  have hUt:U≠⊤:=step_model_finite_value hα.le ha hab hg hi hn x e hE
  have hE':Tendsto (fun s:ℝ=>K*posBallAvg E x ((2+α)*s)) (𝓝[>] 0) (𝓝 0) := by
    have H:=(ENNReal.continuous_const_mul hKt).continuousAt.tendsto.comp (stepError_scaling_tends hE (by positivity:0<2+α))
    simpa [Function.comp_def] using H
  obtain ⟨t,ht0,ht⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hE'.eventually (Iio_mem_nhds hη))
  have hGU:U< U+η:=ENNReal.lt_add_right hUt hη.ne'
  have hS:ContinuousAt (fun r:ℝ=>ENNReal.ofReal ((1+r/(α*t))^d)*U) 0:=
    (ENNReal.continuous_mul_const hUt).continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.add (continuousAt_id.div_const _)).pow d))
  have hS':∀ᶠ r:ℝ in 𝓝 (0:ℝ),ENNReal.ofReal ((1+r/(α*t))^d)*U< U+η:=
    hS.eventually (Iio_mem_nhds (by simpa using hGU))
  have hR:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r ∧ r< t:=
    Ioo_mem_nhdsGT ht0
  filter_upwards [hS'.filter_mono nhdsWithin_le_nhds,hR] with r hsR hrR
  intro y hy
  change y∈ball x r ∧ B y+η< posMax α G y at hy
  have hxy:dist y x< r:=hy.1
  change η< ENNReal.ofReal ((1+α)^d)*posMax 0 (localError E x α r) y
  by_contra! hη'
  have hAll:posMax α G y≤ B y+η:=by
    unfold posMax posApertureAvg
    apply iSup_le;intro s;apply iSup_le;intro z
    split_ifs with hz
    · by_cases hs:t≤ s
      · have H:=large_radius_control hα ht0 hs G x y z hz.2
        have hmono:ENNReal.ofReal ((1+dist y x/(α*t))^d)≤ ENNReal.ofReal ((1+r/(α*t))^d) :=by
          apply ENNReal.ofReal_le_ofReal
          have hden:0<α*t:=mul_pos hα ht0
          have hN:0≤1+dist y x/(α*t):=add_nonneg zero_le_one (div_nonneg dist_nonneg hden.le)
          apply pow_le_pow_left₀ hN _ _
          exact add_le_add_right (div_le_div_of_nonneg_right hxy.le hden.le) _
        exact H.trans ((mul_le_mul_left hmono U).trans (hsR.le.trans (add_le_add_left (upperTraceBound_ge _ _ _ _ _) _)))
      · have hP:posBallAvg P z s≤ B y:=step_average_le_traceBound
          (ENNReal.ofReal_le_ofReal hab) x y z e he hz.1 hz.2 hL
        have hG:posBallAvg G z s≤ posBallAvg P z s+posBallAvg E z s:=by
          apply (posBallAvg_mono z s (data_le_step_add_error ha hab x e)).trans_eq
          exact posBallAvg_add P E (stepData_measurable _ _ x e) z s
        by_cases hr:r≤ s
        · have H:=posAvg_intermediate_error hα.le E x y z hrR.1 hr hxy hz.2
          exact hG.trans (add_le_add hP (H.trans (ht ⟨hz.1,lt_of_not_ge hs⟩).le))
        · exact hG.trans (add_le_add hP ((posAvg_small_error hα.le E x y z hz.1 (lt_of_not_ge hr) hxy hz.2).trans hη'))
    · exact bot_le
  exact (not_lt_of_ge hAll hy.2)

end
end R136

end

/-! ## R136.ActualStepTraces -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem step_upper_trace_density {d:ℕ} (hd:0< d) {α a b:ℝ} (hα:0<α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤ g y)
    (x e:X d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {η:ℝ≥0∞} (hη:0<η) (hηt:η≠⊤):
    Tendsto (fun r:ℝ=>volume {y:X d|y∈ball x r ∧
        upperTraceBound (posMax α (fun z=>ENNReal.ofReal (g z)) x) (ENNReal.ofReal b) x e y+η
        < posMax α (fun z=>ENNReal.ofReal (g z)) y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let G:=fun z:X d=>ENNReal.ofReal (g z)
  let U:=posMax α G x
  let E:=stepError g a b x e
  let B:=fun y:X d=>upperTraceBound U (ENNReal.ofReal b) x e y
  let K:=ENNReal.ofReal ((1+α)^d)
  let K':=ENNReal.ofReal ((2+α)^d)
  let C:ℝ≥0∞:=(3:ℝ≥0∞)^d*K*K'/η
  have hK:0< K:=ENNReal.ofReal_pos.mpr (by positivity)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hK't:K'≠⊤:=ENNReal.ofReal_ne_top
  have hC:C≠⊤:=ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hKt) hK't) hη.ne'
  have hT:Tendsto (fun r:ℝ=>C*posBallAvg E x ((2+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    have H:=(ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp (stepError_scaling_tends hE (by positivity:0<2+α))
    simpa [Function.comp_def] using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT (Eventually.of_forall fun _=>zero_le)
  have he':∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r:=self_mem_nhdsWithin
  filter_upwards [step_upper_bad_subset hα ha hab hg hi hn x e he hE hη,he'] with r hsub hr
  let bad:Set (X d):={y:X d|y∈ball x r ∧ B y+η< posMax α G y}
  have hs:0<(2+α)*r:=by positivity
  have hV:volume (ball x ((2+α)*r))=K'*volume (ball x r):=by
    rw [volume_ball_scale x hs,volume_ball_scale x hr,mul_pow,ENNReal.ofReal_mul (by positivity:0≤(2+α)^d),mul_assoc]
  have hV0:volume (ball x r)≠0:=(measure_ball_pos volume x hr).ne'
  have hVt:volume (ball x r)≠⊤:=measure_ball_lt_top.ne
  have hloc: (∫⁻ y,localError E x α r y) = posBallAvg E x ((2+α)*r)*volume (ball x ((2+α)*r)):=by
    unfold localError
    rw [lintegral_indicator measurableSet_ball,posAvg_mul_vol E x hs]
  have hsub':bad⊆ {y:X d|η/K< posMax 0 (localError E x α r) y}:=by
    intro y hy
    have H:=hsub hy
    change η< K*posMax 0 (localError E x α r) y at H
    exact (ENNReal.div_lt_iff (Or.inl hK.ne') (Or.inl hKt)).mpr (by simpa [mul_comm] using H)
  have hWeak:=centered_weak_11 hd (localError E x α r)
    (stepError_lintegral_local_finite hi hn ha hab x e α r)
    (ENNReal.div_pos hη.ne' hKt) (ENNReal.div_ne_top hηt hK.ne')
  have hInv:(η/K)⁻¹=η⁻¹*K:=by rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hη.ne') (Or.inl hηt),inv_inv]
  change volume bad/volume (ball x r)≤ C*posBallAvg E x ((2+α)*r)
  calc
    _≤((3:ℝ≥0∞)^d*(∫⁻ y,localError E x α r y)/(η/K))/volume (ball x r):=
      ENNReal.div_le_div_right ((measure_mono hsub').trans hWeak) _
    _=((3:ℝ≥0∞)^d*(posBallAvg E x ((2+α)*r)*(K'*volume (ball x r)))/(η/K))/volume (ball x r):=by rw [hloc,hV]
    _ = _ := by
      unfold C
      simp only [div_eq_mul_inv] at hInv ⊢
      rw [hInv]
      calc
        _ = ((3:ℝ≥0∞)^d*K*K'*η⁻¹*posBallAvg E x ((2+α)*r))*
            (volume (ball x r)*(volume (ball x r))⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hV0 hVt,mul_one]

/-- The actual lower level of the maximal function is uniformly close to its
pointwise value on a neighborhood (the pointwise value is finite). -/
lemma lower_level_near {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    (G:X d→ℝ≥0∞) (x:X d) (hU:posMax α G x≠⊤) {η:ℝ≥0∞} (hη:0<η):
    ∀ᶠ y in 𝓝 x,posMax α G x≤ posMax α G y+η := by
  by_cases hu:posMax α G x=0
  · exact Eventually.of_forall fun y=>by rw [hu];exact zero_le
  have hL:posMax α G x-η< posMax α G x:=ENNReal.sub_lt_self hU hu hη.ne'
  have hE:=posMax_lowerSemicontinuous hα G x (posMax α G x-η) hL
  exact hE.mono fun y hy=>tsub_le_iff_right.mp hy.le

theorem step_lower_trace_density {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0≤α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤ g y)
    (x e:X d)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {η:ℝ≥0∞} (hη:0<η) (hηt:η≠⊤):
    Tendsto (fun r:ℝ=>volume {y:X d|y∈ball x r ∧
      posMax α (fun z=>ENNReal.ofReal (g z)) y+η<
        upperTraceBound (posMax α (fun z=>ENNReal.ofReal (g z)) x) (ENNReal.ofReal b) x e y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  let G:=fun z:X d=>ENNReal.ofReal (g z)
  let U:=posMax α G x
  let E:=stepError g a b x e
  let B:=fun y:X d=>upperTraceBound U (ENNReal.ofReal b) x e y
  have hUt:U≠⊤:=step_model_finite_value hα ha hab hg hi hn x e hE
  obtain ⟨δ,hδ,hLo⟩:=Metric.mem_nhds_iff.mp (lower_level_near hα G x hUt hη)
  have hR:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r ∧ r<δ:=Ioo_mem_nhdsGT hδ
  have hGae:∀ᵐ y ∂volume,G y≤ posMax α G y:=posMax_ge_input_ae hi hn hα
  have hT:Tendsto (fun r:ℝ=>η⁻¹*posBallAvg E x r) (𝓝[>] 0) (𝓝 0) :=by
    have H:=(ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hη.ne')).continuousAt.tendsto.comp hE
    simpa [Function.comp_def] using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT (Eventually.of_forall fun _=>zero_le)
  filter_upwards [hR] with r hr
  let bad:Set (X d):={y:X d|y∈ball x r ∧ posMax α G y+η< B y}
  let S:Set (X d):={y:X d|η≤ E y}
  have hsub:bad ≤ᵐ[volume] (ball x r ∩ S : Set (X d)):=by
    filter_upwards [hGae] with y hGy
    intro hy
    change y∈ball x r ∧ posMax α G y+η< B y at hy
    have hyδ:y∈ball x δ:=ball_subset_ball hr.2.le hy.1
    have hUlo:U≤ posMax α G y+η:=hLo hyδ
    refine ⟨hy.1,?_⟩
    change η≤ E y
    unfold B upperTraceBound at hy
    split_ifs at hy with hhigh
    · have hb:posMax α G y+η< ENNReal.ofReal b:=
        (lt_max_iff.mp hy.2).resolve_left (not_lt_of_ge hUlo)
      by_contra! h
      have hP:=step_le_data_add_error hn ha hab x e y
      rw [stepData_eq_ofReal ha hab,if_pos hhigh] at hP
      exact (not_lt_of_ge ((hP.trans (add_le_add hGy h.le))) ) hb
    · exact (not_lt_of_ge hUlo hy.2).elim
  have hM:=mul_meas_ge_le_lintegral (μ:=volume.restrict (ball x r))
    (stepError_measurable hg a b x e) η
  rw [Measure.restrict_apply (measurableSet_le measurable_const (stepError_measurable hg a b x e)),inter_comm] at hM
  have hV0:volume (ball x r)≠0:=(measure_ball_pos volume x hr.1).ne'
  have hVt:volume (ball x r)≠⊤:=measure_ball_lt_top.ne
  have hM':volume (ball x r∩S)≤(∫⁻ y in ball x r,E y)/η:=
    (ENNReal.le_div_iff_mul_le (Or.inl hη.ne') (Or.inl hηt)).mpr (by simpa [S,E,mul_comm] using hM)
  change volume bad/volume (ball x r)≤η⁻¹*posBallAvg E x r
  calc
    _≤((∫⁻ y in ball x r,E y)/η)/volume (ball x r):=
      ENNReal.div_le_div_right ((measure_mono_ae hsub).trans hM') _
    _=_:=by unfold posBallAvg;simp only [div_eq_mul_inv];ac_rfl

end
end R136

end

/-! ## R136.BVLipschitzPolar -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000

lemma bv_gradient_measurable {d:ℕ} (f:BVSpace d→ℝ):Measurable (gradient f):=by
  unfold gradient
  exact ((InnerProductSpace.toDual ℝ (BVSpace d)).symm.continuous.measurable).comp (measurable_fderiv ℝ f)

lemma bv_gradient_norm {d:ℕ} (f:BVSpace d→ℝ) (x:BVSpace d):
    ‖gradient f x‖=‖fderiv ℝ f x‖:=by
  exact (InnerProductSpace.toDual ℝ (BVSpace d)).symm.norm_map _

lemma bv_gradient_inner {d:ℕ} (f:BVSpace d→ℝ) (x v:BVSpace d):
    @inner ℝ _ _ (gradient f x) v=fderiv ℝ f x v:=
  InnerProductSpace.toDual_symm_apply

lemma bv_gradient_compact_integrable {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0}
    (hL:LipschitzWith C f) (hK:HasCompactSupport f):Integrable (gradient f) volume:=by
  have hK':HasCompactSupport (gradient f):=by
    apply hK.fderiv ℝ |>.mono
    intro x hx
    change gradient f x≠0 at hx
    change fderiv ℝ f x≠0
    intro hz
    apply hx
    unfold gradient
    rw [hz,map_zero]
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport (gradient f))).mp
  letI:IsFiniteMeasure (volume.restrict (tsupport (gradient f))):=isFiniteMeasure_restrict.mpr hK'.measure_lt_top.ne
  apply (integrable_const (C:ℝ)).mono'
    (bv_gradient_measurable f).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [bv_gradient_norm]
  exact norm_fderiv_le_of_lipschitz ℝ hL

lemma bv_lipschitz_ibp {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0} (hL:LipschitzWith C f)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (v:BVSpace d):
    -(∫ x,f x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (gradient f x) v:=by
  obtain ⟨D,hD⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
  have H:=hL.integral_lineDeriv_mul_eq (μ:=volume) hD hK v
  have H1:(∫ x,lineDeriv ℝ f x v*φ x)=∫ x,φ x*@inner ℝ _ _ (gradient f x) v:=by
    apply integral_congr_ae
    filter_upwards [hL.ae_differentiableAt (μ:=volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv,bv_gradient_inner,mul_comm]
  have H2:(∫ x,lineDeriv ℝ φ x (-v)*f x)= -(∫ x,f x*fderiv ℝ φ x v):=by
    simp_rw [(hφ.differentiable (by norm_num) _).lineDeriv_eq_fderiv,map_neg,neg_mul,mul_comm _ (f _),integral_neg]
  exact H2.symm.trans (H.symm.trans H1)

/-- A genuine compactly supported Lipschitz function carries only the
Lebesgue absolutely continuous gradient, by Rademacher and exact IBP. -/
def compactLipschitzPolar {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0}
    (hL:LipschitzWith C f) (hK:HasCompactSupport f):PolarGradient univ f:=
  densityPolar volume (gradient f) (bv_gradient_measurable f) (bv_gradient_compact_integrable hL hK)
    (fun φ hφ hφK v=>bv_lipschitz_ibp hL φ hφ hφK v)

lemma compactLipschitzPolar_ac {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0}
    (hL:LipschitzWith C f) (hK:HasCompactSupport f):(compactLipschitzPolar hL hK).mass≪volume:=
  withDensity_absolutelyContinuous _ _

end
end R136

end

/-! ## R136.ActualLargeRadiusLipschitz -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma ballAvg_translate {d:ℕ} [Nonempty (Fin d)] (g:BVSpace d→ℝ) (x v:BVSpace d)
    {s:ℝ} (hs:0< s):ballAvg g (x+v) s=ballAvg (fun y=>g (y+v)) x s:=by
  unfold ballAvg
  rw [volume_ball_scale (x+v) hs,volume_ball_scale x hs]
  congr 1
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball,
    ←integral_add_right_eq_self (μ:=(volume:Measure (BVSpace d))) ((ball (x+v) s).indicator g) v]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have H:y+v∈ball (x+v) s↔y∈ball x s:=by
    rw [mem_ball,mem_ball,dist_add_right]
  change (ball (x+v) s).indicator g (y+v)=(ball x s).indicator (fun q=>g (q+v)) y
  by_cases hy:y∈ball x s
  · rw [indicator_of_mem hy,indicator_of_mem (H.mpr hy)]
  · rw [indicator_of_notMem hy,indicator_of_notMem (fun h=>hy (H.mp h))]

lemma ballAvg_BV_translation {d:ℕ} [Nonempty (Fin d)] {g:BVSpace d→ℝ}
    (hg:Integrable g volume) (G:PolarGradient univ g) (x v:BVSpace d) {s:ℝ} (hs:0< s):
    |ballAvg g (x+v) s-ballAvg g x s|≤
      ((G.mass univ).toReal/(volume (ball x s)).toReal)*‖v‖:=by
  have hI:Integrable (fun y=>g (y+v)) volume:=hg.comp_add_right v
  rw [ballAvg_translate g x v hs]
  have h:=ballAvg_sub_abs_le hI.integrableOn hg.integrableOn (z:=x) (s:=s)
  have hErr:Integrable (fun y=>|g (y+v)-g y|) volume:=(hI.sub hg).abs
  have hT:=bv_translation_lintegral hg.locallyIntegrable G v
  have hRt:ENNReal.ofReal ‖v‖*G.mass univ≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.finite.ne
  rw [←ofReal_integral_eq_lintegral_ofReal hErr (Eventually.of_forall fun _=>abs_nonneg _)] at hT
  have hR:=ENNReal.toReal_mono hRt hT
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _)] at hR
  have hS: (∫ y in ball x s,|g (y+v)-g y|)≤∫ y,|g (y+v)-g y|:=
    setIntegral_le_integral hErr (Eventually.of_forall fun _=>abs_nonneg _)
  refine h.trans ((div_le_div_of_nonneg_right (hS.trans hR) ENNReal.toReal_nonneg).trans_eq ?_)
  ring

/-- The actual large-radius maximal average, with all real s≥ t and all
admissible centers, is a bounded supremum of real ball averages. -/
def largeMax {d:ℕ} (α t:ℝ) (g:BVSpace d→ℝ) (x:BVSpace d):ℝ:=
  sSup {a:ℝ|∃ s:ℝ,∃v:BVSpace d,t≤ s ∧ ‖v‖≤α*s ∧ a=ballAvg g (x+v) s}

lemma largeMax_nonempty {d:ℕ} {α t:ℝ} (hα:0≤α) (ht:0< t) (g:BVSpace d→ℝ)
    (x:BVSpace d):({a:ℝ|∃ s:ℝ,∃v:BVSpace d,t≤ s ∧ ‖v‖≤α*s ∧ a=ballAvg g (x+v) s}).Nonempty:=
  ⟨_,t,0,le_rfl,by simpa using mul_nonneg hα ht.le,rfl⟩

lemma volume_ball_radius_mono_real {d:ℕ} [Nonempty (Fin d)] (x z:BVSpace d) {t s:ℝ}
    (ht:0< t) (hs:t≤ s):(volume (ball x t)).toReal≤(volume (ball z s)).toReal:=by
  rw [volume_ball_scale x ht,volume_ball_scale z (ht.trans_le hs)]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unitVolume_ne_top _))
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hs _)) _)

lemma largeMax_bdd {d:ℕ} [Nonempty (Fin d)] {t:ℝ} (ht:0< t) (α:ℝ)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (x:BVSpace d):
    BddAbove {a:ℝ|∃ s:ℝ,∃v:BVSpace d,t≤ s ∧ ‖v‖≤α*s ∧ a=ballAvg g (x+v) s}:=by
  refine ⟨(∫ y,|g y|)/(volume (ball (0:BVSpace d) t)).toReal,?_⟩
  rintro a ⟨s,v,hs,_,rfl⟩
  have hT:0<(volume (ball (0:BVSpace d) t)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
  have hI:(∫ y in ball (x+v) s,g y)≤∫ y,|g y|:=by
    calc
      _≤∫ y in ball (x+v) s,|g y|:=integral_mono hg.integrableOn hg.abs.integrableOn (fun _=>le_abs_self _)
      _≤_:=setIntegral_le_integral hg.abs (Eventually.of_forall fun _=>abs_nonneg _)
  unfold ballAvg
  exact (div_le_div_of_nonneg_right hI ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) hT (volume_ball_radius_mono_real 0 (x+v) ht hs))

lemma largeMax_ge_avg {d:ℕ} [Nonempty (Fin d)] {α t s:ℝ} (ht:0< t)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (x v:BVSpace d) (hs:t≤ s) (hv:‖v‖≤α*s):
    ballAvg g (x+v) s≤ largeMax α t g x:=
  le_csSup (largeMax_bdd ht α hg x) ⟨s,v,hs,hv,rfl⟩

lemma largeMax_nonneg {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0< t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y) (x:BVSpace d):
    0≤ largeMax α t g x:=
  (div_nonneg (integral_nonneg (fun y=>hn y)) ENNReal.toReal_nonneg).trans
    (largeMax_ge_avg ht hg x 0 le_rfl (by simpa using mul_nonneg hα ht.le))

/-- The actual H_t in the manuscript is globally Lipschitz, with exact
BV-translation-based constant |Dg|(R^d)/|B(0,t)|. -/
theorem largeMax_lipschitz {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0< t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (G:PolarGradient univ g):
    LipschitzWith ⟨(G.mass univ).toReal/(volume (ball (0:BVSpace d) t)).toReal,by positivity⟩
      (largeMax α t g):=by
  let C:ℝ:=(G.mass univ).toReal/(volume (ball (0:BVSpace d) t)).toReal
  have hC:0≤ C:=by unfold C;positivity
  have hT:0<(volume (ball (0:BVSpace d) t)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
  have H(x y:BVSpace d):largeMax α t g x≤ largeMax α t g y+C*dist x y:=by
    unfold largeMax at ⊢
    apply csSup_le (largeMax_nonempty hα ht g x)
    rintro _ ⟨s,v,hs,hv,rfl⟩
    have hA:=ballAvg_BV_translation hg G (y+v) (x-y) (ht.trans_le hs)
    rw [show y+v+(x-y)=x+v by abel] at hA
    have hB: (G.mass univ).toReal/(volume (ball (y+v) s)).toReal≤ C:=
      div_le_div_of_nonneg_left ENNReal.toReal_nonneg hT (volume_ball_radius_mono_real 0 (y+v) ht hs)
    have hL:ballAvg g (y+v) s≤ largeMax α t g y:=largeMax_ge_avg ht hg y v hs hv
    rw [←dist_eq_norm] at hA
    have hh:=mul_le_mul_of_nonneg_right hB (dist_nonneg (x:=x) (y:=y))
    have hA':ballAvg g (x+v) s-ballAvg g (y+v) s≤ C*dist x y:=
      (le_abs_self _).trans (hA.trans hh)
    change ballAvg g (x+v) s≤ largeMax α t g y+C*dist x y
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_sub_le_iff]
  constructor
  · change largeMax α t g x - largeMax α t g y ≤ C*dist x y
    linarith [H x y]
  · rw [dist_comm x y]
    change largeMax α t g y - largeMax α t g x ≤ C*dist y x
    linarith [H y x]

end
end R136

end

/-! ## R136.ActualContinuousContact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma posMax_ae_congr_all {d:ℕ} {f h:BVSpace d→ℝ≥0∞} (he:f=ᵐ[(volume:Measure (BVSpace d))]h) (α:ℝ):
    posMax α f=posMax α h:=by
  have HB(x:BVSpace d) (r:ℝ):posBallAvg f x r=posBallAvg h x r:=by
    unfold posBallAvg
    rw [lintegral_congr_ae (ae_restrict_of_ae he)]
  unfold posMax posApertureAvg
  simp_rw [HB]

lemma strongApproxValue_nonneg {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (hn:∀y,0≤ u y) {x:BVSpace d} {L:ℝ} (hL:strongApproxValue u x L):0≤ L:=
  strongApproxValue_order (locallyIntegrable_const 0) hn (strongApproxValue_const x 0) hL

lemma strongApproxValue_continuous {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d}
    (hu:ContinuousAt u x):strongApproxValue u x (u x):=by
  unfold strongApproxValue
  rw [tendsto_order]
  refine ⟨fun a ha=>False.elim (not_lt_of_ge ((zero_le : 0≤ a)) ha),?_⟩
  intro a ha
  obtain ⟨b,hb,hba⟩:=exists_between ha
  have hfin:b≠⊤:=ne_top_of_lt hba
  have hT:0< b.toReal:=ENNReal.toReal_pos hb.ne' hfin
  have hE:∀ᶠ y in 𝓝 x,|u y-u x|< b.toReal:=by
    exact (hu.sub continuousAt_const).abs.eventually (Iio_mem_nhds (by simpa using hT))
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp hE
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  apply lt_of_le_of_lt _ hba
  rw [←posAvg_const x hr.1 b]
  unfold posBallAvg
  apply ENNReal.div_le_div_right
  apply setLIntegral_mono' measurableSet_ball
  intro y hy
  rw [←ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (hE (ball_subset_ball hr.2.le hy)).le

lemma posMax_nonnegative_ae_finite {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y):
    ∀ᵐ y ∂volume,posMax α (fun y=>ENNReal.ofReal (g y)) y≠⊤:=by
  have hd:0< d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  apply apertureMax_ae_finite hd hα
  rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hn)]
  exact ENNReal.ofReal_ne_top

lemma indicator_posAvg_density {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) (r:ℝ):
    posBallAvg (fun y=>ENNReal.ofReal (setIndicator E y)) x r=volume (ball x r∩E)/volume (ball x r):=by
  unfold posBallAvg setIndicator
  have he:(fun y:BVSpace d=>ENNReal.ofReal (E.indicator (fun _=>(1:ℝ)) y))=E.indicator (fun _=>(1:ℝ≥0∞)):=by
    funext y
    by_cases hy:y∈E <;> simp [hy]
  rw [he,lintegral_indicator hE,setLIntegral_one,Measure.restrict_apply hE,inter_comm]

lemma strong_superlevelOne_density {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u)
    {x:BVSpace d} {t:ℝ} (h:strongApproxValue (superlevelIndicator u t) x 1):
    Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ t< u y}/volume (ball x r)) (𝓝[>] 0) (𝓝 1):=by
  let E:Set (BVSpace d):={y|t< u y}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have hEq:superlevelIndicator u t=setIndicator E:=by
    funext y
    unfold superlevelIndicator setIndicator E
    by_cases hy:t< u y <;> simp [hy]
  have hL:strongApproxValue (setIndicator E) x 1:=by rwa [hEq] at h
  have hA:=indicator_mean_tends_one hE x hL
  have hA':=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA
  rw [ENNReal.ofReal_one] at hA'
  apply hA'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change ENNReal.ofReal (realBallMean (setIndicator E) x r)=volume (ball x r∩E)/volume (ball x r)
  rw [←posBallAvg_real_local (setIndicator_localIntegrable hE) (fun y=>(setIndicator_bounds E y).1) x hr,
    indicator_posAvg_density hE x r]

lemma strong_superlevelZero_density {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u)
    {x:BVSpace d} {t:ℝ} (h:strongApproxValue (superlevelIndicator u t) x 0):
    Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ t< u y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
  let E:Set (BVSpace d):={y|t< u y}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have hEq:superlevelIndicator u t=setIndicator E:=by
    funext y
    unfold superlevelIndicator setIndicator E
    by_cases hy:t< u y <;> simp [hy]
  rw [hEq] at h
  unfold strongApproxValue at h
  simp_rw [sub_zero,abs_of_nonneg (setIndicator_bounds E _).1,indicator_posAvg_density hE] at h
  exact h

end
end R136

end

/-! ## R136.ActualStrictRadius -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma largeMax_le_posMax {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0< t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    (x:BVSpace d) (hU:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    largeMax α t g x≤(posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal:=by
  unfold largeMax
  apply csSup_le (largeMax_nonempty hα ht g x)
  rintro _ ⟨s,v,hs,hv,rfl⟩
  have H:=posAvg_le_max (g:=fun y=>ENNReal.ofReal (g y)) (ht.trans_le hs)
    (show dist (x+v) x≤α*s by simpa [dist_eq_norm] using hv)
  rw [posBallAvg_real hg hn (x+v) (ht.trans_le hs)] at H
  have hn':0≤ ballAvg g (x+v) s:=div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg
  simpa only [ENNReal.toReal_ofReal hn'] using ENNReal.toReal_mono hU H

lemma strong_const_stepError {d:ℕ} {g:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (hL:strongApproxValue g x L) (e:BVSpace d):
    Tendsto (fun r:ℝ=>posBallAvg (stepError g L L x e) x r) (𝓝[>] 0) (𝓝 0):=by
  unfold stepError
  unfold strongApproxValue at hL
  simpa only [ite_self] using hL

lemma strong_input_max_finite {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue g x L):
    posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤ ∧
      ENNReal.ofReal L≤ posMax α (fun y=>ENNReal.ofReal (g y)) x:=by
  let e:=EuclideanSpace.single (Classical.choice (inferInstance:Nonempty (Fin d))) (1:ℝ)
  have he:‖e‖=1:=by simp [e]
  have hL0:=strongApproxValue_nonneg hg.locallyIntegrable hn hL
  refine ⟨step_model_finite_value hα hL0 le_rfl hm hg hn x e (strong_const_stepError hL e),?_⟩
  simpa only [tsub_self,zero_mul,add_zero] using
    step_model_contact_lower hα hL0 le_rfl hm hn x e he (strong_const_stepError hL e)

lemma small_radius_uniform_from_strong {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue g x L) {η:ℝ≥0∞} (hη:0<η):
    ∃t:ℝ,0< t ∧ ∀ r : ℝ, 0 < r → r < t → ∀ z : BVSpace d, dist z x ≤ α*r →
      posBallAvg (fun y=>ENNReal.ofReal (g y)) z r≤ ENNReal.ofReal L+η:=by
  let E:=fun y=>ENNReal.ofReal |g y-L|
  let K:=ENNReal.ofReal ((1+α)^d)
  have hT:Tendsto (fun r:ℝ=>K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
      (stepError_scaling_tends hL (by positivity:0<1+α))
  obtain ⟨t,ht,hB⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hT.eventually (Iio_mem_nhds hη))
  refine ⟨t,ht,?_⟩
  intro r hr hrt z hz
  have hErr:=posBallAvg_shifted_error hα E x z hr hz
  have hErr':posBallAvg E z r≤η:=hErr.trans (hB ⟨hr,hrt⟩).le
  calc
    _≤ posBallAvg (fun y=>ENNReal.ofReal L+E y) z r:=by
      apply posBallAvg_mono
      intro y
      change ENNReal.ofReal (g y) ≤ ENNReal.ofReal L + ENNReal.ofReal |g y-L|
      rw [←ENNReal.ofReal_add (strongApproxValue_nonneg hg.locallyIntegrable hn hL) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (g y-L)])
    _=ENNReal.ofReal L+posBallAvg E z r:=by rw [posAvg_add aemeasurable_const,posAvg_const z hr]
    _≤_:=add_le_add_right hErr' _

/-- At an actual strong continuity point with strict maximal detachment, all
small radii can be discarded. There is a dyadic cutoff with exact equality
to the genuine large-radius maximal function. -/
theorem strict_contact_large_radius {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue g x L)
    (hStrict:ENNReal.ofReal L< posMax α (fun y=>ENNReal.ofReal (g y)) x):
    ∃ k:ℕ,(posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal=largeMax α (dyadicRadius k) g x:=by
  let U:=posMax α (fun y=>ENNReal.ofReal (g y)) x
  have hFin:U≠⊤:=(strong_input_max_finite hα hm hg hn hL).1
  have hL0:=strongApproxValue_nonneg hg.locallyIntegrable hn hL
  let η:ℝ≥0∞:=ENNReal.ofReal ((U.toReal-L)/2)
  have hLT:L< U.toReal:=by
    have h:=ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hFin |>.mpr hStrict
    simpa only [ENNReal.toReal_ofReal hL0] using h
  have hη:0<η:=ENNReal.ofReal_pos.mpr (by linarith)
  have hgap:ENNReal.ofReal L+η< U:=by
    change ENNReal.ofReal L+ENNReal.ofReal ((U.toReal-L)/2)< U
    rw [←ENNReal.ofReal_add hL0 (by linarith:0≤(U.toReal-L)/2)]
    conv_rhs => rw [←ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_lt_ofReal_iff (by have := ENNReal.toReal_nonneg (a:=U);linarith) |>.mpr (by linarith)
  obtain ⟨t,ht,hsmall⟩:=small_radius_uniform_from_strong hα hm hg hn hL hη
  obtain ⟨k,hk⟩:=(dyadicRadius_tends.eventually (Iio_mem_nhds ht)).exists
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  refine ⟨k,le_antisymm ?_ (largeMax_le_posMax hs hα hg hn x hFin)⟩
  have H : U ≤ max (ENNReal.ofReal L+η) (ENNReal.ofReal (largeMax α s g x)):=by
    unfold U posMax posApertureAvg
    apply iSup_le;intro r;apply iSup_le;intro z
    split_ifs with hz
    · by_cases hh:r< s
      · exact (hsmall r hz.1 (hh.trans hk) z hz.2).trans (le_max_left _ _)
      · have hzr:‖z-x‖≤α*r:=by simpa [dist_eq_norm] using hz.2
        have HA:=largeMax_ge_avg hs hg x (z-x) (le_of_not_gt hh) hzr
        rw [show x+(z-x)=z by abel] at HA
        rw [posBallAvg_real hg hn z hz.1]
        exact (ENNReal.ofReal_le_ofReal HA).trans (le_max_right _ _)
    · exact bot_le
  have HB:U≤ ENNReal.ofReal (largeMax α s g x):=(le_max_iff.mp H).resolve_left (not_le_of_gt hgap)
  simpa only [ENNReal.toReal_ofReal (largeMax_nonneg hs hα hg hn x)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top HB

end
end R136

end

/-! ## R136.ActualOutputContact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def actualMaxReal {d:ℕ} (α:ℝ) (g:BVSpace d→ℝ) (x:BVSpace d):ℝ:=
  (posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal

lemma actualMaxReal_measurable {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (g:BVSpace d→ℝ):
    Measurable (actualMaxReal α g):=(posMax_measurable hα _).ennreal_toReal

/-- The true maximal function's precise value agrees with its pointwise
value at simultaneous strong continuity points of input and output.
This uses the actual density trace estimate for a constant input model. -/
theorem strong_input_output_contact_value {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0<α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    {x:BVSpace d} {L V:ℝ} (hL:strongApproxValue g x L)
    (hV:strongApproxValue (actualMaxReal α g) x V):V=actualMaxReal α g x:=by
  classical
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let U:=actualMaxReal α g
  have hFin:M x≠⊤:=(strong_input_max_finite hα.le hm hg hn hL).1
  have hML:ENNReal.ofReal L≤ M x:=(strong_input_max_finite hα.le hm hg hn hL).2
  have hV0:0≤ V:=strongApproxValue_nonneg hUloc (fun _=>ENNReal.toReal_nonneg) hV
  have hM0:0≤(M x).toReal:=ENNReal.toReal_nonneg
  have hUm:Measurable U:=actualMaxReal_measurable hα.le _
  have hd:0< d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  change V=(M x).toReal
  apply le_antisymm
  · by_contra! h
    let t:ℝ:=(V+(M x).toReal)/2
    have ht0:0< t:=by unfold t;linarith
    have htV:t< V:=by unfold t;linarith
    have hMt:(M x).toReal< t:=by unfold t;linarith
    let η:ℝ≥0∞:=ENNReal.ofReal ((t-(M x).toReal)/2)
    have hη:0<η:=ENNReal.ofReal_pos.mpr (by linarith)
    have hηt:M x+η< ENNReal.ofReal t:=by
      unfold η
      conv_lhs => arg 1; rw [←ENNReal.ofReal_toReal hFin]
      rw [←ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
      exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr (by linarith)
    let e:=EuclideanSpace.single (Classical.choice (inferInstance:Nonempty (Fin d))) (1:ℝ)
    have he:‖e‖=1:=by simp [e]
    have H:=step_upper_trace_density hd hα (strongApproxValue_nonneg hg.locallyIntegrable hn hL)
      le_rfl hm hg hn x e he (strong_const_stepError hL e) hη ENNReal.ofReal_ne_top
    have hB:∀ y,upperTraceBound (M x) (ENNReal.ofReal L) x e y=M x:=by
      intro y
      unfold upperTraceBound
      split_ifs <;> simp [max_eq_left hML]
    change Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ upperTraceBound (M x) (ENNReal.ofReal L) x e y+η< M y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0) at H
    simp_rw [hB] at H
    have hOne:=strong_superlevelOne_density hUm (strongApprox_superlevel_one hUloc hV htV)
    have hLe:∀ r : ℝ, volume {y:BVSpace d|y∈ball x r ∧ t< U y}/volume (ball x r)≤
      volume {y:BVSpace d|y∈ball x r ∧ M x+η< M y}/volume (ball x r):=by
      intro r
      apply ENNReal.div_le_div_right
      apply measure_mono
      intro y hy
      refine ⟨hy.1,?_⟩
      exact hηt.trans (((ENNReal.ofReal_lt_ofReal_iff (show 0< U y from ht0.trans hy.2)).mpr hy.2).trans_le ENNReal.ofReal_toReal_le)
    have HH: (1:ℝ≥0∞)≤0:=le_of_tendsto_of_tendsto hOne H (Eventually.of_forall hLe)
    norm_num at HH
  · by_contra! h
    let t:ℝ:=(V+(M x).toReal)/2
    have ht0:0< t:=by unfold t;linarith
    have hVt:V< t:=by unfold t;linarith
    have htM:t<(M x).toReal:=by unfold t;linarith
    have htM':ENNReal.ofReal t< M x:=by
      rw [←ENNReal.ofReal_toReal hFin]
      exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans htM)).mpr htM
    have hnbr:=posMax_lowerSemicontinuous hα.le (fun y=>ENNReal.ofReal (g y)) x (ENNReal.ofReal t) htM'
    obtain ⟨ε,hε,hN⟩:=Metric.mem_nhds_iff.mp hnbr
    have hZero:=strong_superlevelZero_density hUm (strongApprox_superlevel_zero hUloc hV hVt)
    have hEq:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),volume {y:BVSpace d|y∈ball x r ∧ t< U y}/volume (ball x r)=1:=by
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr
      have hAe:=posMax_nonnegative_ae_finite hα.le hg hn
      have hsub:ball x r≤ᵐ[(volume:Measure (BVSpace d))] {y:BVSpace d|y∈ball x r ∧ t< U y}:=by
        filter_upwards [hAe] with y hy hyB
        refine ⟨hyB,?_⟩
        have HY:ENNReal.ofReal t< M y:=hN (ball_subset_ball hr.2.le hyB)
        have HT:(ENNReal.ofReal t).toReal<(M y).toReal:= (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hy).mpr HY
        change t < (M y).toReal
        simpa only [ENNReal.toReal_ofReal ht0.le] using HT
      have hVol:volume {y:BVSpace d|y∈ball x r ∧ t< U y}=volume (ball x r):=
        le_antisymm (measure_mono (fun _ hy=>hy.1)) (measure_mono_ae hsub)
      rw [hVol,ENNReal.div_self (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne]
    have HH:=tendsto_nhds_unique hZero (tendsto_const_nhds.congr' (hEq.mono fun _ h=>h.symm))
    norm_num at HH

end
end R136

end

/-! ## R136.BVLipschitzCutoff -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

lemma lipschitz_product_bounded {d:ℕ} {f g:BVSpace d→ℝ} {C D:ℝ≥0}
    (hf:LipschitzWith C f) (hg:LipschitzWith D g)
    {A B:ℝ} (hA:0≤ A) (hB:0≤ B) (hfB:∀x,|f x|≤ A) (hgB:∀x,|g x|≤ B):
    LipschitzWith ⟨A*D+B*C,by positivity⟩ (fun x=>f x*g x):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (f x*g x) (f y*g y)≤(A*(D:ℝ)+B*(C:ℝ))*dist x y
  rw [Real.dist_eq]
  have hF:=hf.dist_le_mul x y
  have hG:=hg.dist_le_mul x y
  rw [Real.dist_eq] at hF hG
  calc
    _=|f x*(g x-g y)+(f x-f y)*g y|:=congrArg abs (by ring)
    _≤|f x*(g x-g y)|+|(f x-f y)*g y|:=abs_add_le _ _
    _≤ A*((D:ℝ)*dist x y)+((C:ℝ)*dist x y)*B:=by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hfB x) hG (abs_nonneg _) hA)
        (mul_le_mul hF (hgB y) (abs_nonneg _) (mul_nonneg (NNReal.coe_nonneg C) dist_nonneg))
    _=_:=by ring

lemma largeMax_uniform_bound {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0< t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y):
    ∀ x,|largeMax α t g x|≤(∫ y,|g y|)/(volume (ball (0:BVSpace d) t)).toReal:=by
  intro x
  rw [abs_of_nonneg (largeMax_nonneg ht hα hg hn x)]
  unfold largeMax
  apply csSup_le (largeMax_nonempty hα ht g x)
  rintro _ ⟨s,v,hs,hv,rfl⟩
  have hT:0<(volume (ball (0:BVSpace d) t)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
  have hI:(∫ y in ball (x+v) s,g y)≤∫ y,|g y|:=by
    calc
      _≤∫ y in ball (x+v) s,|g y|:=integral_mono hg.integrableOn hg.abs.integrableOn (fun _=>le_abs_self _)
      _≤_:=setIntegral_le_integral hg.abs (Eventually.of_forall fun _=>abs_nonneg _)
  unfold ballAvg
  exact (div_le_div_of_nonneg_right hI ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) hT (volume_ball_radius_mono_real 0 (x+v) ht hs))

/-- Cut a bounded global Lipschitz large-radius maximal function off without
changing it on any prescribed compact ball. Actual resulting variation is
Lebesgue a.c., by Rademacher and the genuine derivative representation. -/
theorem largeMax_local_AC_comparator {d:ℕ} [Nonempty (Fin d)] {α t:ℝ}
    (ht:0< t) (hα:0≤α) {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y)
    (G:PolarGradient univ g) (k:ℕ):
    ∃ w:BVSpace d→ℝ,∃ H:PolarGradient univ w,
      Integrable w volume ∧ H.mass≪volume ∧
      ∀ x∈ball (0:BVSpace d) ((k:ℝ)+1),strongApproxValue w x (largeMax α t g x):=by
  obtain ⟨φ,hφ,hK,_,hRange,hOne⟩:=compact_smooth_cutoff
    (isCompact_closedBall (0:BVSpace d) ((k:ℝ)+1)) isOpen_univ (subset_univ _)
  let f:=largeMax α t g
  have hf:=largeMax_lipschitz ht hα hg G
  obtain ⟨C,hC⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
  let B:ℝ:=(∫ y,|g y|)/(volume (ball (0:BVSpace d) t)).toReal
  have hB:0≤ B:=div_nonneg (integral_nonneg fun _=>abs_nonneg _) ENNReal.toReal_nonneg
  let w:=fun x=>φ x*f x
  have hW:=lipschitz_product_bounded hC hf zero_le_one hB
    (fun x=>by rw [abs_of_nonneg (hRange x).1];exact (hRange x).2)
    (largeMax_uniform_bound ht hα hg hn)
  have hWK:HasCompactSupport w:=hK.mul_right
  have hWI:Integrable w volume:=hW.continuous.integrable_of_hasCompactSupport hWK
  refine ⟨w,compactLipschitzPolar hW hWK,hWI,compactLipschitzPolar_ac hW hWK,?_⟩
  intro x hx
  have hEq:w x=f x:=by unfold w;rw [hOne x (ball_subset_closedBall hx),one_mul]
  change strongApproxValue w x (f x)
  rw [←hEq]
  exact strongApproxValue_continuous hW.continuous.continuousAt

end
end R136

end
