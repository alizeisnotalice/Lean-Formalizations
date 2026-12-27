module

public import R136.BVLipschitzCutoff
public import R136.BVFullLocality
public import R136.DensityEndpoint
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! ## R136.ActualNoCantorOutput -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma singular_submeasure_zero_on_equal_ac {d:ℕ} {ν μ ζ:Measure (BVSpace d)}
    (hν:ν≤μ) (hSing:ν⟂ₘ volume) (hζ:ζ≪volume) {A:Set (BVSpace d)} (hA:MeasurableSet A)
    (hEq:μ.restrict A=ζ.restrict A):ν A=0:=by
  obtain ⟨N,hN,hνN,hVol⟩:=hSing
  have hνR:ν.restrict Nᶜ=ν:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];simpa using hνN)
  apply le_antisymm ?_ (zero_le)
  calc
    ν A=(ν.restrict Nᶜ) A:=by rw [hνR]
    _=ν (A∩Nᶜ):=Measure.restrict_apply hA
    _≤μ (A∩Nᶜ):=hν _
    _=(μ.restrict A) Nᶜ:=by rw [Measure.restrict_apply hN.compl,inter_comm]
    _=(ζ.restrict A) Nᶜ:=by rw [hEq]
    _≤ζ Nᶜ:=Measure.restrict_le_self _
    _=0:=hζ hVol

/-- The true maximal-output Cantor variation vanishes once the output has
an actual finite gradient and is locally integrable. This proves the
Cantor-elimination argument of Theorem 1.2 from the actual contact theorem,
the actual constant-step trace inequality, and the actual large-radius
Lipschitz bound. The global output-BV existence theorem itself is a separate
preprint (2612.07139). -/
theorem actual_maximal_no_Cantor_of_actualBV {n:ℕ} {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀y,0≤ g y)
    (G:PolarGradient univ g)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    haveI:IsFiniteMeasure K.mass:=⟨K.finite⟩
    actualCantorMass K.mass n=0:=by
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let U:=actualMaxReal α g
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let ν:=actualCantorMass K.mass n
  have hν:ν≤ K.mass:=actualCantorMass_le _ _
  have hνH:=actualCantorMass_null K.mass n
  have hνS:=actualCantorMass_singular K.mass n
  let S:=strongContinuityLocus g∩strongContinuityLocus U
  have hS:MeasurableSet S:=(strongContinuityLocus_measurable hg).inter (strongContinuityLocus_local_measurable hUloc)
  have hνSfull:∀ᵐ x ∂ν,x∈S:=by
    filter_upwards [actualBV_diffuse_strongApprox_ae hg G ν hνH,
      actualBV_diffuse_local_strongApprox_ae hUloc K ν hνH] with x hx hy
    exact ⟨hx,hy⟩
  have hStrong (x:BVSpace (n+1)) (hx:x∈S):
      strongApproxValue g x (actualPreciseRep g x) ∧ strongApproxValue U x (U x) ∧ M x≠⊤ ∧
      actualPreciseRep g x≤ U x:=by
    have hL:=hx.1
    rw [strongContinuityLocus_canonical hg] at hL
    obtain ⟨V,hV⟩:=hx.2
    have hVal:=strong_input_output_contact_value hα hm hg hn hUloc hL hV
    have hFin: M x≠⊤:=(strong_input_max_finite hα.le hm hg hn hL).1
    have hVu:strongApproxValue U x (U x):=by
      rw [hVal] at hV
      exact hV
    refine ⟨hL,hVu,hFin,?_⟩
    have H:=ENNReal.toReal_mono hFin (strong_input_max_finite hα.le hm hg hn hL).2
    change actualPreciseRep g x ≤ (M x).toReal
    simpa only [ENNReal.toReal_ofReal (strongApproxValue_nonneg hg.locallyIntegrable hn hL)] using H
  let A:=S∩{x|U x=actualPreciseRep g x}
  have hA:MeasurableSet A:=hS.inter (measurableSet_eq_fun (actualMaxReal_measurable hα.le g) (actualPreciseRep_measurable hg))
  have hGA:G.mass A=0:=by
    have H:=actual_strongContinuity_strict_contact α hα hg hn G
    rw [ae_restrict_iff' (strongContinuityLocus_measurable hg)] at H
    have hAe:∀ᵐ x ∂G.mass,x∉A:=by
      filter_upwards [H] with x hx hxA
      have hs:=hStrong x hxA.1
      have hE:ENNReal.ofReal (actualPreciseRep g x)=M x:=by
        rw [←hxA.2]
        exact ENNReal.ofReal_toReal hs.2.2.1
      have hlt:=hx hxA.1.1
      rw [hE] at hlt
      exact lt_irrefl _ hlt
    rw [ae_iff] at hAe
    simpa using hAe
  have hKA:K.mass A=0:=by
    have H:=actualBV_mass_eq_on_strongContact hg.locallyIntegrable hUloc G K hA
      (fun x hx=>by
        have hs:=hStrong x hx.1
        exact ⟨actualPreciseRep g x,hs.1,hx.2 ▸ hs.2.1⟩)
    have H' := congrArg (fun μ:Measure (BVSpace (n+1))=>μ univ) H
    simpa [hGA] using H'.symm
  have hνA:ν A=0:=le_antisymm ((hν A).trans_eq hKA) (zero_le)
  let B(k:ℕ):Set (BVSpace (n+1)):=S∩{x|U x=largeMax α (dyadicRadius k) g x}
  have hB(k:ℕ):MeasurableSet (B k):=hS.inter (measurableSet_eq_fun (actualMaxReal_measurable hα.le g)
    (largeMax_lipschitz (dyadicRadius_pos k) hα.le hg G).continuous.measurable)
  have hνB(k:ℕ):ν (B k)=0:=by
    have hPart(j:ℕ):ν (B k∩ball (0:BVSpace (n+1)) ((j:ℝ)+1))=0:=by
      let C:=B k∩ball (0:BVSpace (n+1)) ((j:ℝ)+1)
      have hC:MeasurableSet C:=(hB k).inter measurableSet_ball
      obtain ⟨w,H,hw,hH,hApprox⟩:=largeMax_local_AC_comparator (dyadicRadius_pos k) hα.le hg hn G j
      have hEq:=actualBV_mass_eq_on_strongContact hUloc hw.locallyIntegrable K H hC
        (fun x hx=>by
          have hs:=hStrong x hx.1.1
          refine ⟨U x,hs.2.1,?_⟩
          rw [hx.1.2]
          exact hApprox x hx.2)
      exact singular_submeasure_zero_on_equal_ac hν hνS hH hC hEq
    have hCover:B k⊆⋃j:ℕ,B k∩ball (0:BVSpace (n+1)) ((j:ℝ)+1):=by
      intro x hx
      obtain ⟨j,hj⟩:=exists_nat_gt ‖x‖
      refine mem_iUnion.mpr ⟨j,hx,?_⟩
      simp only [mem_ball,dist_zero_right]
      linarith
    exact le_antisymm ((measure_mono hCover).trans (measure_iUnion_null hPart).le) (zero_le)
  have hCover:S⊆A∪⋃k,B k:=by
    intro x hx
    have hs:=hStrong x hx
    by_cases h:U x=actualPreciseRep g x
    · exact Or.inl ⟨hx,h⟩
    · have hLt:actualPreciseRep g x< U x:=lt_of_le_of_ne hs.2.2.2 (Ne.symm h)
      have hL0:=strongApproxValue_nonneg hg.locallyIntegrable hn hs.1
      have hStrict:ENNReal.ofReal (actualPreciseRep g x)< M x:=by
        rw [←ENNReal.ofReal_toReal hs.2.2.1]
        exact (ENNReal.ofReal_lt_ofReal_iff (hL0.trans_lt hLt)).mpr hLt
      obtain ⟨k,hk⟩:=strict_contact_large_radius hα.le hm hg hn hs.1 hStrict
      exact Or.inr (mem_iUnion.mpr ⟨k,hx,hk⟩)
  have hSzero:ν S=0:=le_antisymm ((measure_mono hCover).trans (measure_union_null hνA (measure_iUnion_null hνB)).le) (zero_le)
  have hR:ν.restrict S=ν:=Measure.restrict_eq_self_of_ae_mem hνSfull
  have hνzero:ν=0:=hR.symm.trans (Measure.restrict_eq_zero.mpr hSzero)
  exact hνzero

/-- Invariance by equality a.e. removes the measurable-representative
restriction in the no-Cantor theorem. -/
theorem actual_maximal_no_Cantor {n:ℕ} {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y)
    (G:PolarGradient univ g) (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    haveI:IsFiniteMeasure K.mass:=⟨K.finite⟩
    actualCantorMass K.mass n=0:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (BVSpace (n+1)))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hn y)]
  have hi':Integrable g' volume:=hg.congr he
  have hM:=posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:actualMaxReal α g=actualMaxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun hM x)
  have H:=actual_maximal_no_Cantor_of_actualBV hα hm' hi' (fun _=>abs_nonneg _) (polarGradient_ae_congr G he)
    (hU ▸ hUloc) (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))
  exact H

end
end R136

end

/-! ## R136.ActualBoxBV -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def bvBox {d:ℕ} (a b:Fin d→ℝ):Set (BVSpace d):=
  {x|∀ i:Fin d,a i< x i ∧ x i< b i}

def boxIndicator {d:ℕ} (a b:Fin d→ℝ):BVSpace d→ℝ:=
  (bvBox a b).indicator (fun _=>1)

lemma bvBox_measurable {d:ℕ} (a b:Fin d→ℝ):MeasurableSet (bvBox a b):=by
  let e:=(MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm
  have hEq:bvBox a b=e ⁻¹' (Set.pi univ (fun i=>Ioo (a i) (b i))):=by
    ext x
    change (∀i,a i< x i ∧ x i< b i) ↔ ∀i∈(univ:Set (Fin d)),a i< x i ∧ x i< b i
    simp
  rw [hEq]
  exact e.measurable (MeasurableSet.univ_pi fun _=>measurableSet_Ioo)

lemma bvBox_volume {d:ℕ} (a b:Fin d→ℝ):
    volume (bvBox a b)=∏ i:Fin d,ENNReal.ofReal (b i-a i):=by
  classical
  let e:=(MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm
  have hEq:bvBox a b=e ⁻¹' (Set.pi univ (fun i=>Ioo (a i) (b i))):=by
    ext x
    change (∀i,a i< x i ∧ x i< b i) ↔ ∀i∈(univ:Set (Fin d)),a i< x i ∧ x i< b i
    simp
  rw [hEq,(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
     (MeasurableSet.univ_pi (fun i=>measurableSet_Ioo)).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ioo]
  
lemma boxIndicator_measurable {d:ℕ} (a b:Fin d→ℝ):Measurable (boxIndicator a b):=
  measurable_const.indicator (bvBox_measurable a b)

lemma boxIndicator_integrable {d:ℕ} (a b:Fin d→ℝ):Integrable (boxIndicator a b) volume:=by
  have hV:volume (bvBox a b)<⊤:=by
    rw [bvBox_volume]
    exact ENNReal.prod_lt_top (fun i _=>ENNReal.ofReal_lt_top)
  exact (integrable_indicator_iff (bvBox_measurable a b)).mpr
    (integrableOn_const (hC:=by simp) (hs:=hV.ne))

lemma bvBox_nonneg {d:ℕ} (a b:Fin d→ℝ) (x:BVSpace d):0≤ boxIndicator a b x:=by
  unfold boxIndicator
  by_cases hx:x∈bvBox a b <;> simp [hx]

lemma boxIndicator_le_one {d:ℕ} (a b:Fin d→ℝ) (x:BVSpace d):boxIndicator a b x≤1:=by
  unfold boxIndicator
  by_cases hx:x∈bvBox a b <;> simp [hx]

def transverseBox {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ):Set (Fin n→ℝ):=
  Set.pi univ (fun j=>Ioo (a (i.succAbove j)) (b (i.succAbove j)))

lemma transverseBox_measurable {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ):
    MeasurableSet (transverseBox i a b):=
  MeasurableSet.univ_pi (fun _=>measurableSet_Ioo)

lemma transverseBox_finite {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ):
    volume (transverseBox i a b)<⊤:=by
  unfold transverseBox
  rw [MeasureTheory.volume_pi_pi]
  exact ENNReal.prod_lt_top (fun _ _=>by rw [Real.volume_Ioo];exact ENNReal.ofReal_lt_top)

lemma box_slice {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ) (z:Fin n→ℝ) (t:ℝ):
    boxIndicator a b (coordinateLine i z t)=
      (transverseBox i a b).indicator (fun _=>(1:ℝ)) z*(Ioo (a i) (b i)).indicator (fun _=>(1:ℝ)) t:=by
  have H:coordinateLine i z t∈bvBox a b↔z∈transverseBox i a b ∧ t∈Ioo (a i) (b i):=by
    constructor
    · intro hx
      refine ⟨?_,?_⟩
      · intro j _
        change a (i.succAbove j)< z j ∧ z j< b (i.succAbove j)
        rw [←coordinateLine_other i z t j]
        exact hx _
      · change a i< t ∧ t< b i
        rw [←coordinateLine_same i z t]
        exact hx i
    · rintro ⟨hz,ht⟩ j
      refine Fin.succAboveCases i ?_ (fun k=>?_) j
      · simpa only [coordinateLine_same,mem_Ioo] using ht
      · simpa only [coordinateLine_other,mem_Ioo] using hz k (mem_univ k)
  unfold boxIndicator
  by_cases hz:z∈transverseBox i a b <;> by_cases ht:t∈Ioo (a i) (b i) <;> simp [H,hz,ht]

/-- Directional test action of a genuine axis-parallel box is bounded by
twice the transverse Euclidean volume times the test sup norm; exact line
FTC and Fubini, including the open interval boundary. -/
lemma box_action_bound {n:ℕ} {a b:Fin (n+1)→ℝ} (hab:∀i,a i≤ b i)
    (i:Fin (n+1)) (φ:BVTestSpace (n+1)) {B:ℝ} (hB:0≤ B) (hBd:∀x,|φ.1 x|≤ B):
    |∫ x,boxIndicator a b x*fderiv ℝ φ.1 x (EuclideanSpace.single i 1)|≤
      (2*(volume (transverseBox i a b)).toReal)*B:=by
  let v:=EuclideanSpace.single i (1:ℝ)
  let F:=fun x:BVSpace (n+1)=>boxIndicator a b x*fderiv ℝ φ.1 x v
  have hI:Integrable F volume:=local_test_product_integrable (boxIndicator_integrable a b).locallyIntegrable
    φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 v
  have hMP:MeasurePreserving (coordSplit i).symm:= (coordSplit_preserving i).symm _
  have hInt:Integrable (fun p:ℝ×(Fin n→ℝ)=>F ((coordSplit i).symm p)) (volume:Measure (ℝ×(Fin n→ℝ))):=
    (hMP.integrable_comp_emb (coordSplit i).symm.measurableEmbedding).mpr hI
  have hInt':Integrable (fun p:ℝ×(Fin n→ℝ)=>F ((coordSplit i).symm p))
      ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))):=hInt
  have hEq:∫ x,F x=∫ z:Fin n→ℝ,∫ t:ℝ,F (coordinateLine i z t):=by
    rw [←hMP.integral_comp' F]
    change (∫ p:ℝ×(Fin n→ℝ),F ((coordSplit i).symm p) ∂((volume:Measure ℝ).prod volume))=_
    rw [integral_prod_symm _ hInt']
    rfl
  have lineEq(z:Fin n→ℝ):(∫ t:ℝ,F (coordinateLine i z t))=
      (transverseBox i a b).indicator (fun _=>(1:ℝ)) z*
      (φ.1 (coordinateLine i z (b i))-φ.1 (coordinateLine i z (a i))):=by
    unfold F
    simp_rw [box_slice,mul_assoc]
    rw [integral_const_mul]
    congr 1
    rw [←coordinateLine_test_FTC i z (φ.2.1.of_le (by norm_num)) (hab i),←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases ht:t∈Ioo (a i) (b i) <;> simp [ht,v]
  change |∫ x,F x|≤_
  rw [hEq]
  simp_rw [lineEq]
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hC:Integrable ((transverseBox i a b).indicator (fun _=>(2*B))) volume:=
    (integrable_indicator_iff (transverseBox_measurable i a b)).mpr
      (integrableOn_const (hC:=by finiteness) (hs:=(transverseBox_finite i a b).ne))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) hC
    (Eventually.of_forall fun z=>?_)).trans_eq ?_
  · change ‖(transverseBox i a b).indicator (fun _=>(1:ℝ)) z*(φ.1 (coordinateLine i z (b i))-φ.1 (coordinateLine i z (a i)))‖≤(transverseBox i a b).indicator (fun _=>2*B) z
    by_cases hz:z∈transverseBox i a b
    · rw [indicator_of_mem hz,indicator_of_mem hz,one_mul,Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hBd (coordinateLine i z (b i)),hBd (coordinateLine i z (a i))])
    · simp [hz]
  · rw [integral_indicator (transverseBox_measurable i a b),integral_const,smul_eq_mul,Measure.real_def,
      Measure.restrict_apply_univ]
    ring

/-- Genuine BV certificate for every bounded axis-parallel open box. -/
theorem actual_box_BV {n:ℕ} (a b:Fin (n+1)→ℝ) (hab:∀i,a i≤ b i):
    ActualBV (boxIndicator a b):=by
  have hI:=boxIndicator_integrable a b
  refine ⟨hI,?_⟩
  obtain ⟨G,_⟩:=actualGradient_of_sup_actions (boxIndicator a b) hI.locallyIntegrable
    (fun i=>2*(volume (transverseBox i a b)).toReal) (fun _=>by positivity)
    (fun i φ B hB hb=>by
      change ‖-(∫ x,boxIndicator a b x*fderiv ℝ φ.1 x (EuclideanSpace.single i 1))‖≤_
      rw [norm_neg,Real.norm_eq_abs]
      exact box_action_bound hab i φ hB hb)
  exact ⟨G⟩

end
end R136

end

/-! ## R136.ActualBVSobolev -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

def bvSobolevExponent (d:ℕ):ℝ:=Real.conjExponent (d:ℝ)

lemma bvSobolevExponent_pos {d:ℕ} (hd:2≤ d):0< bvSobolevExponent d:=by
  have h:Real.HolderConjugate (d:ℝ) (bvSobolevExponent d):=
    .conjExponent (by exact_mod_cast (show 1< d by omega))
  exact h.symm.pos

lemma bvSobolevExponent_eq {d:ℕ} (hd:2≤ d):bvSobolevExponent d=(d:ℝ)/(d-1):=by
  exact (Real.HolderConjugate.conjExponent (show 1<(d:ℝ) by exact_mod_cast (show 1< d by omega))).conjugate_eq

def bvSobolevConstant (d:ℕ):ℝ≥0∞:=
  max 1 (lintegralPowLePowLIntegralFDerivConst (volume:Measure (BVSpace d)) (bvSobolevExponent d))

lemma bvSobolevConstant_pos (d:ℕ):0< bvSobolevConstant d:=
  zero_lt_one.trans_le (le_max_left _ _)
lemma bvSobolevConstant_finite (d:ℕ):bvSobolevConstant d≠⊤:=by
  unfold bvSobolevConstant
  exact max_ne_top ENNReal.one_ne_top ENNReal.coe_ne_top

/-- Actual BV Sobolev inequality for a compactly supported locally
integrable datum with a genuine finite polar gradient. It follows by
kernel-verified smooth Gagliardo-Nirenberg, BV mollification, and Fatou. -/
theorem actualBV_compact_sobolev {d:ℕ} (hd:2≤ d)
    {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hK:HasCompactSupport u)
    (G:PolarGradient univ u):
    (∫⁻ x,ENNReal.ofReal |u x| ^ bvSobolevExponent d)≤
      bvSobolevConstant d*(G.mass univ)^bvSobolevExponent d:=by
  let p:=bvSobolevExponent d
  have hp:0< p:=bvSobolevExponent_pos hd
  have hpC:Real.HolderConjugate (Module.finrank ℝ (BVSpace d)) p:=by
    rw [finrank_euclideanSpace_fin]
    exact .conjExponent (by exact_mod_cast (show 1< d by omega))
  let F:=fun j x=>ENNReal.ofReal |mollification u j x| ^ p
  have hSmooth(j:ℕ):ContDiff ℝ 1 (mollification u j):=
    (shrinkingBump d j).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu (shrinkingBump d j).contDiff_normed
  have hCompact(j:ℕ):HasCompactSupport (mollification u j):=
    hK.convolution (lsmul ℝ ℝ) (shrinkingBump d j).hasCompactSupport_normed
  have hMeas(j:ℕ):Measurable (F j):=(hSmooth j).continuous.abs.measurable.ennreal_ofReal.pow_const p
  have hLimit:∀ᵐ x ∂volume,liminf (fun j=>F j x) atTop=ENNReal.ofReal |u x| ^ p:=by
    filter_upwards [mollification_ae_tends hu] with x hx
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx.abs))
    exact H.liminf_eq
  have hUpper(j:ℕ):(∫⁻ x,F j x)≤ bvSobolevConstant d*(G.mass univ)^p:=by
    have H:=lintegral_pow_le_pow_lintegral_fderiv (volume:Measure (BVSpace d)) (hSmooth j) (hCompact j) hpC
    simp only [←ofReal_norm,Real.norm_eq_abs] at H
    refine H.trans ?_
    apply mul_le_mul (le_max_right _ _) (ENNReal.rpow_le_rpow (mollification_total_energy hu G j) hp.le) (zero_le) (zero_le)
  calc
    _ = ∫⁻ x,liminf (fun j=>F j x) atTop:=lintegral_congr_ae (hLimit.mono fun _ h=>h.symm)
    _ ≤ liminf (fun j=>∫⁻ x,F j x) atTop:=lintegral_liminf_le hMeas
    _≤_:=liminf_le_of_le (h:=fun b hb=>by obtain ⟨j,hj⟩:=hb.exists;exact hj.trans (hUpper j))

/-- The global compact-set isoperimetric estimate for actual indicator BV. -/
theorem actual_compact_isoperimetric {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (hK:HasCompactSupport (setIndicator E))
    (G:PolarGradient univ (setIndicator E)):
    (volume E)^(1/bvSobolevExponent d)≤
      (bvSobolevConstant d)^(1/bvSobolevExponent d)*G.mass univ:=by
  have H:=actualBV_compact_sobolev hd (setIndicator_localIntegrable hE) hK G
  let p:=bvSobolevExponent d
  have hp:0< p:=bvSobolevExponent_pos hd
  have hEq:(fun x=>ENNReal.ofReal |setIndicator E x| ^ p)=E.indicator (fun _=>(1:ℝ≥0∞)):=by
    funext x
    unfold setIndicator
    by_cases hx:x∈E <;> simp [hx,ENNReal.zero_rpow_of_pos hp]
  change (∫⁻ x,ENNReal.ofReal |setIndicator E x| ^ p)≤ bvSobolevConstant d*(G.mass univ)^p at H
  rw [hEq,lintegral_indicator hE,setLIntegral_one] at H
  have HH:=ENNReal.rpow_le_rpow H (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp [hp.ne'],ENNReal.rpow_one] at HH
  exact HH

end
end R136

end

/-! ## R136.SmoothAnnularCutoff -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def radialStepBump:ContDiffBump (0:ℝ):=⟨1/4,1,by norm_num,by norm_num⟩
def radialStep (t:ℝ):ℝ:=radialStepBump (max t 0)

lemma radialStep_range (t:ℝ):0≤ radialStep t ∧ radialStep t≤1:=
  ⟨radialStepBump.nonneg,radialStepBump.le_one⟩
lemma radialStep_one {t:ℝ} (ht:t≤1/4):radialStep t=1:=by
  apply radialStepBump.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  change max t 0≤(1/4:ℝ)
  exact max_le ht (by norm_num)
lemma radialStep_zero {t:ℝ} (ht:1≤ t):radialStep t=0:=by
  apply radialStepBump.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact ht.trans (le_max_left _ _)

lemma radialStep_smooth:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) radialStep:=by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht:0< t
  · apply (radialStepBump.contDiffAt (x:=t)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    unfold radialStep
    rw [max_eq_left hs.le]
  · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    have h: t<(1/4:ℝ):=(le_of_not_gt ht).trans_lt (by norm_num)
    filter_upwards [Iio_mem_nhds h] with s hs
    exact radialStep_one hs.le

lemma max_zero_lipschitz:LipschitzWith 1 (fun t:ℝ=>max t 0):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  exact abs_max_sub_max_le_abs _ _ _

def radialStepC:ℝ≥0:=Classical.choose
  (ContDiff.lipschitzWith_of_hasCompactSupport radialStepBump.hasCompactSupport
    (radialStepBump.contDiff (n:=1)) (by norm_num))

lemma radialStep_lipschitz:LipschitzWith radialStepC radialStep:=by
  have h:LipschitzWith radialStepC radialStepBump:=Classical.choose_spec
    (ContDiff.lipschitzWith_of_hasCompactSupport radialStepBump.hasCompactSupport
      (radialStepBump.contDiff (n:=1)) (by norm_num))
  have he : radialStep = (fun t : ℝ => radialStepBump (max t 0)) := by funext t; unfold radialStep; rfl
  rw [he]
  simpa only [mul_one,Function.comp_def] using h.comp max_zero_lipschitz

def annularCutoff {d:ℕ} (x:BVSpace d) (r h:ℝ) (y:BVSpace d):ℝ:=
  radialStep ((‖y-x‖^2-r^2)/((r+h)^2-r^2))

def annularCutoffC:ℝ:=2*(radialStepC:ℝ)+1
lemma annularCutoffC_pos:0< annularCutoffC:=by unfold annularCutoffC;positivity

lemma annularCutoff_smooth {d:ℕ} (x:BVSpace d) (r h:ℝ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (annularCutoff x r h):=by
  have hSq:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun y:BVSpace d=>‖y-x‖^2):=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact radialStep_smooth.comp ((hSq.sub contDiff_const).div_const _)

lemma annularCutoff_range {d:ℕ} (x:BVSpace d) (r h:ℝ) (y:BVSpace d):
    0≤ annularCutoff x r h y ∧ annularCutoff x r h y≤1:=radialStep_range _

lemma annularCutoff_one {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h)
    {y:BVSpace d} (hy:y∈closedBall x r):annularCutoff x r h y=1:=by
  have hD:0<(r+h)^2-r^2:=by nlinarith
  apply radialStep_one
  have hY:‖y-x‖≤ r:=by simpa [mem_closedBall,dist_eq_norm] using hy
  have hsq:‖y-x‖^2≤ r^2:=pow_le_pow_left₀ (norm_nonneg _) hY _
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) hD.le).trans (by norm_num)

lemma annularCutoff_zero {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h)
    {y:BVSpace d} (hy:y∉ball x (r+h)):annularCutoff x r h y=0:=by
  have hD:0<(r+h)^2-r^2:=by nlinarith
  apply radialStep_zero
  have hY:r+h≤‖y-x‖:=by simpa [mem_ball,dist_eq_norm,not_lt] using hy
  apply (le_div_iff₀ hD).mpr
  rw [one_mul]
  exact sub_le_sub_right (pow_le_pow_left₀ (by positivity:r+h≥0) hY _) _

lemma annularCutoff_support {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h):
    tsupport (annularCutoff x r h)⊆closedBall x (r+h):=by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  apply ball_subset_closedBall
  by_contra hn
  exact hy (annularCutoff_zero x hr hh hn)

lemma annularCutoff_compact {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h):
    HasCompactSupport (annularCutoff x r h):=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (annularCutoff_support x hr hh)

lemma annularCutoff_deriv_zero_inside {d:ℕ} (x:BVSpace d) {r h:ℝ}
    (hr:0< r) (hh:0< h) {y:BVSpace d} (hy:y∈ball x r):
    fderiv ℝ (annularCutoff x r h) y=0:=by
  have H:HasFDerivAt (fun _:BVSpace d=>(1:ℝ)) (0:BVSpace d→L[ℝ]ℝ) y:=hasFDerivAt_const (1:ℝ) y
  apply HasFDerivAt.fderiv
  apply H.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact annularCutoff_one x hr hh (ball_subset_closedBall hz)

lemma annularCutoff_deriv_zero_outside {d:ℕ} (x:BVSpace d) {r h:ℝ}
    (hr:0< r) (hh:0< h) {y:BVSpace d} (hy:y∉closedBall x (r+h)):
    fderiv ℝ (annularCutoff x r h) y=0:=by
  have H:HasFDerivAt (fun _:BVSpace d=>(0:ℝ)) (0:BVSpace d→L[ℝ]ℝ) y:=hasFDerivAt_const (0:ℝ) y
  apply HasFDerivAt.fderiv
  apply H.congr_of_eventuallyEq
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
  exact annularCutoff_zero x hr hh (fun H=>hz (ball_subset_closedBall H))

lemma annularCutoff_deriv_bound {d:ℕ} (x:BVSpace d) {r h:ℝ}
    (hr:0< r) (hh:0< h) (y v:BVSpace d):
    |fderiv ℝ (annularCutoff x r h) y v|≤ annularCutoffC/h*‖v‖:=by
  have hC:0≤ annularCutoffC:=annularCutoffC_pos.le
  by_cases hy:y∈closedBall x (r+h)
  · let D:ℝ:=(r+h)^2-r^2
    have hD:0< D:=by unfold D;nlinarith
    let A:=fun z:BVSpace d=>(‖z-x‖^2-r^2)/D
    have hA:HasFDerivAt A (D⁻¹ • (2 • innerSL ℝ (y-x))) y:=by
      have H:=(((hasFDerivAt_id y).sub_const x).norm_sq.sub_const (r^2)).const_mul D⁻¹
      convert H using 1
      · funext z;unfold A;simp only [id_eq];ring
      · simp only [id_eq,ContinuousLinearMap.comp_id]
    have hφ:=((radialStep_smooth.differentiable (by norm_num) (A y)).hasFDerivAt.comp y hA)
    change |fderiv ℝ (radialStep ∘ A) y v|≤_
    rw [hφ.fderiv]
    have H1:‖fderiv ℝ radialStep (A y)‖≤ radialStepC:=norm_fderiv_le_of_lipschitz ℝ radialStep_lipschitz
    have hY:‖y-x‖≤ r+h:=by simpa [mem_closedBall,dist_eq_norm] using hy
    have H2:‖(D⁻¹ • (2 • innerSL ℝ (y-x))) v‖≤(2/h)*‖v‖:=by
      simp only [_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonneg hD.le,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      rw [two_smul,←two_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have HH:=abs_real_inner_le_norm (y-x) v
      have Hdiv:(r+h)/D≤1/h:=by
        apply (div_le_div_iff₀ hD hh).mpr
        unfold D;nlinarith
      calc
        _≤ D⁻¹*(2*(‖y-x‖*‖v‖)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left HH (by norm_num)) (inv_nonneg.mpr hD.le)
        _≤ D⁻¹*(2*((r+h)*‖v‖)):=by gcongr
        _=2*((r+h)/D)*‖v‖:=by ring
        _≤_:=by
          have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hdiv (by norm_num:0≤(2:ℝ))) (norm_nonneg v)
          simpa only [div_eq_mul_inv,one_mul] using H
    rw [←Real.norm_eq_abs]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul H1 H2 (norm_nonneg _) (NNReal.coe_nonneg _))).trans ?_
    unfold annularCutoffC
    calc
      _=(2*(radialStepC:ℝ))*(‖v‖/h):=by ring
      _≤(2*(radialStepC:ℝ)+1)*(‖v‖/h):=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg _) hh.le)
      _=_:=by ring
  · rw [annularCutoff_deriv_zero_outside x hr hh hy,_root_.zero_apply,abs_zero]
    exact mul_nonneg (div_nonneg hC hh.le) (norm_nonneg _)

end
end R136

end

/-! ## R136.BVLocalCutoffMass -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Local signed distribution product bound for actual tests; the cutoff
support, not a global variation norm, determines the first term. -/
theorem actualBV_cutoff_mass_bound {d:ℕ} {u φ:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) {K:Set (BVSpace d)} (hKm:MeasurableSet K) (hKS:tsupport φ⊆K)
    (A:ℝ) (hA0:0≤ A) (hA:∀ x,‖φ x‖≤ A) :
    ∃ H:PolarGradient univ (fun x=>φ x*u x),
      H.mass univ≤∑ i:Fin d,ENNReal.ofReal (3*(A*(G.mass K).toReal+
        ∫ x,|u x*fderiv ℝ φ x (EuclideanSpace.single i 1)|)):=by
  let w:=fun x=>φ x*u x
  have hw:Integrable w volume:=compact_cutoff_integrable hu hφ.continuous hK
  let D (i:Fin d):ℝ:=∫ x,|u x*fderiv ℝ φ x (EuclideanSpace.single i 1)|
  let C (i:Fin d):ℝ:=A*(G.mass K).toReal+D i
  have hD (i:Fin d):0≤ D i:=integral_nonneg fun _=>abs_nonneg _
  obtain ⟨H,hH⟩:=actualGradient_of_sup_actions w hw.locallyIntegrable C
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
      have hS:tsupport h⊆K:=by
        apply (tsupport_mul_subset_left (f:=φ) (g:=ψ.1)).trans hKS
      have hT:=distribution_test_mass_bound (restrictPolar G K hKm (subset_univ _)) h hh hhK hS (B:=A*B) (mul_nonneg hA0 hB)
        (fun x=>by rw [show h x=φ x*ψ.1 x by rfl,norm_mul];exact mul_le_mul (hA x) (by simpa only [Real.norm_eq_abs] using hBound x) (norm_nonneg _) hA0) v
      change |∫ x,u x*fderiv ℝ h x v|≤ A*B*‖v‖*((G.mass.restrict K) univ).toReal at hT
      rw [hv,mul_one,Measure.restrict_apply_univ,hE] at hT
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
  exact ⟨H,hH⟩


end
end R136

end

/-! ## R136.PerimeterVolume -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def perimeterVolume {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) (r:ℝ):ℝ:=
  (volume (E∩ball x r)).toReal

lemma perimeterVolume_nonneg {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) (r:ℝ):
    0≤ perimeterVolume E x r:=ENNReal.toReal_nonneg
lemma perimeterVolume_mono {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d):Monotone (perimeterVolume E x):=by
  intro r R hr
  exact ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    (measure_mono (inter_subset_inter_right E (ball_subset_ball hr)))

lemma perimeterVolume_shell_measure {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h):
    (volume (E∩(closedBall x (r+h)\ball x r))).toReal=perimeterVolume E x (r+h)-perimeterVolume E x r:=by
  have hSub:E∩ball x r⊆E∩closedBall x (r+h):=inter_subset_inter_right E ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)
  have hD:E∩(closedBall x (r+h)\ball x r)=(E∩closedBall x (r+h))\(E∩ball x r):=by
    ext y;constructor
    · rintro ⟨hy,h1,h2⟩;exact ⟨⟨hy,h1⟩,fun H=>h2 H.2⟩
    · rintro ⟨⟨hy,h1⟩,h2⟩;exact ⟨hy,h1,fun H=>h2 ⟨hy,H⟩⟩
  rw [hD,measure_diff hSub (hE.inter measurableSet_ball).nullMeasurableSet
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne,ENNReal.toReal_sub_of_le (measure_mono hSub)
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne]
  have he:closedBall x (r+h)=ᵐ[(volume:Measure (BVSpace d))] ball x (r+h):=by
    exact (ae_eq_of_subset_of_measure_ge (μ:=(volume:Measure (BVSpace d))) ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x (r+h)).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  have hEB:(E∩closedBall x (r+h):Set (BVSpace d))=ᵐ[(volume:Measure (BVSpace d))] (E∩ball x (r+h):Set (BVSpace d)):=by
    filter_upwards [he] with y hy
    exact and_congr_right fun _=>hy
  rw [measure_congr hEB]
  rfl

/-- For actual indicator data, a smooth annular test directional derivative
has integral bounded by C |v|/h times the true annular volume. -/
lemma indicator_annular_action_bound {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h) (v:BVSpace d):
    (∫ y,|setIndicator E y*fderiv ℝ (annularCutoff x r h) y v|)≤
      annularCutoffC/h*‖v‖*(perimeterVolume E x (r+h)-perimeterVolume E x r):=by
  let S:=E∩(closedBall x (r+h)\ball x r)
  have hS:MeasurableSet S:=hE.inter (measurableSet_closedBall.diff measurableSet_ball)
  have hSF:volume S<⊤:=(measure_mono (show S⊆closedBall x (r+h) from fun y hy=>hy.2.1)).trans_lt measure_closedBall_lt_top
  let C:=annularCutoffC/h*‖v‖
  have hC:0≤ C:=mul_nonneg (div_nonneg annularCutoffC_pos.le hh.le) (norm_nonneg _)
  have hI:Integrable (fun y=>|setIndicator E y*fderiv ℝ (annularCutoff x r h) y v|) volume:=
    (local_test_product_integrable (setIndicator_localIntegrable hE) _ ((annularCutoff_smooth x r h).of_le (by norm_num))
      (annularCutoff_compact x hr hh) v).abs
  have hJ:Integrable (S.indicator (fun _=>C)) volume:=
    (integrable_indicator_iff hS).mpr (integrableOn_const (hs:=hSF.ne))
  have hP(y:BVSpace d):|setIndicator E y*fderiv ℝ (annularCutoff x r h) y v|≤ S.indicator (fun _=>C) y:=by
    by_cases hy:y∈S
    · rw [indicator_of_mem hy,show setIndicator E y=1 from indicator_of_mem hy.1 _,one_mul]
      exact annularCutoff_deriv_bound x hr hh y v
    · rw [indicator_of_notMem hy]
      by_cases hEy:y∈E
      · have H: y∈ball x r ∨ y∉closedBall x (r+h):=by
          by_contra! H
          exact hy ⟨hEy,H.2,H.1⟩
        rcases H with H|H
        · rw [annularCutoff_deriv_zero_inside x hr hh H,_root_.zero_apply,mul_zero,abs_zero]
        · rw [annularCutoff_deriv_zero_outside x hr hh H,_root_.zero_apply,mul_zero,abs_zero]
      · simp [setIndicator,indicator_of_notMem hEy]
  refine (integral_mono hI hJ hP).trans_eq ?_
  rw [integral_indicator hS,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_comm]
  exact congrArg (fun t=>C*t) (perimeterVolume_shell_measure hE x hr hh)

/-- Actual compact smooth truncation of a finite-perimeter indicator;
the BV variation estimate only charges the outer ball and the annulus
volume. A fixed dimensional factor is harmless for the density theorem. -/
theorem annular_indicator_BV {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h):
    ∃ H:PolarGradient univ (fun y=>annularCutoff x r h y*setIndicator E y),
      H.mass univ≤ ENNReal.ofReal
        (3*(d:ℝ)*((G.mass (closedBall x (r+h))).toReal+
          annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r))):=by
  obtain ⟨H,hH⟩:=actualBV_cutoff_mass_bound (setIndicator_localIntegrable hE) G
    (annularCutoff_smooth x r h) (annularCutoff_compact x hr hh) measurableSet_closedBall
    (annularCutoff_support x hr hh) 1 zero_le_one
    (fun y=>by rw [Real.norm_of_nonneg (annularCutoff_range x r h y).1];exact (annularCutoff_range x r h y).2)
  refine ⟨H,hH.trans ?_⟩
  let M:ℝ:=(G.mass (closedBall x (r+h))).toReal+annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r)
  have hM:0≤ M:=add_nonneg ENNReal.toReal_nonneg (mul_nonneg (div_nonneg annularCutoffC_pos.le hh.le) (sub_nonneg.mpr (perimeterVolume_mono E x (le_add_of_nonneg_right hh.le))))
  have HH(i:Fin d): (ENNReal.ofReal (3*(1*(G.mass (closedBall x (r+h))).toReal+
        ∫ y,|setIndicator E y*fderiv ℝ (annularCutoff x r h) y (EuclideanSpace.single i 1)|)))≤ ENNReal.ofReal (3*M):=by
    have Hh:=indicator_annular_action_bound hE x hr hh (EuclideanSpace.single i (1:ℝ))
    have hv:‖EuclideanSpace.single i (1:ℝ)‖=1:=by simp
    rw [hv,mul_one] at Hh
    apply ENNReal.ofReal_le_ofReal
    unfold M
    linarith
  calc
    _≤∑ _i:Fin d,ENNReal.ofReal (3*M):=Finset.sum_le_sum fun i _=>HH i
    _=ENNReal.ofReal (3*(d:ℝ)*M):=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (by norm_num:0≤(3:ℝ)) hM)]
      simp [Finset.sum_const,nsmul_eq_mul]
      ring

end
end R136

end

/-! ## R136.PerimeterIsoperimetric -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def perimeterIsoperimetricC (d:ℕ):ℝ:=
  max 1 ((bvSobolevConstant d)^(1/bvSobolevExponent d)).toReal * (3*(d:ℝ))
lemma perimeterIsoperimetricC_pos {d:ℕ} (hd:2≤ d):0< perimeterIsoperimetricC d:=by
  unfold perimeterIsoperimetricC
  exact mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (mul_pos (by norm_num) (by exact_mod_cast (show 0< d by omega)))

/-- A finite-radius isoperimetric comparison, without any reduced-boundary
or Gauss–Green structure theorem: enclosed volume to codim power is charged
to true outer variation plus transition-annular volume divided by width. -/
theorem perimeter_isoperimetric_with_shell {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E)) (x:BVSpace d)
    {r h:ℝ} (hr:0< r) (hh:0< h):
    (perimeterVolume E x r)^(1/bvSobolevExponent d)≤
      perimeterIsoperimetricC d*((G.mass (closedBall x (r+h))).toReal+
        annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r)):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  let w:=fun y=>annularCutoff x r h y*setIndicator E y
  have hWK:HasCompactSupport w:=(annularCutoff_compact x hr hh).mul_right
  have hWI:Integrable w volume:=compact_cutoff_integrable (setIndicator_localIntegrable hE)
    (annularCutoff_smooth x r h).continuous (annularCutoff_compact x hr hh)
  obtain ⟨H,hH⟩:=annular_indicator_BV hE G x hr hh
  let p:=bvSobolevExponent d
  have hp:0< p:=bvSobolevExponent_pos hd
  have hB:volume (E∩ball x r)≤∫⁻ y,ENNReal.ofReal |w y|^p:=by
    rw [←setLIntegral_one,←lintegral_indicator (hE.inter measurableSet_ball)]
    apply lintegral_mono
    intro y
    by_cases hy:y∈E∩ball x r
    · rw [indicator_of_mem hy]
      have hw:w y=1:=by unfold w setIndicator;rw [annularCutoff_one x hr hh (ball_subset_closedBall hy.2),indicator_of_mem hy.1,one_mul]
      change 1≤ ENNReal.ofReal |w y| ^ p
      rw [hw,abs_one,ENNReal.ofReal_one,ENNReal.one_rpow]
    · rw [indicator_of_notMem hy];exact zero_le
  have hSob:=actualBV_compact_sobolev hd hWI.locallyIntegrable hWK H
  have hPow:=ENNReal.rpow_le_rpow (hB.trans hSob) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp [hp.ne'],ENNReal.rpow_one] at hPow
  let Q:ℝ:=(G.mass (closedBall x (r+h))).toReal+annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r)
  have hQ:0≤ Q:=add_nonneg ENNReal.toReal_nonneg (mul_nonneg (div_nonneg annularCutoffC_pos.le hh.le)
    (sub_nonneg.mpr (perimeterVolume_mono E x (le_add_of_nonneg_right hh.le))))
  have hFin: (bvSobolevConstant d)^(1/p)*ENNReal.ofReal (3*(d:ℝ)*Q)≠⊤:=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (show 0≤1/p by positivity) (bvSobolevConstant_finite d)) ENNReal.ofReal_ne_top
  have Hreal:=ENNReal.toReal_mono hFin (hPow.trans (mul_le_mul_right hH _))
  rw [←ENNReal.toReal_rpow,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity:0≤3*(d:ℝ)*Q)] at Hreal
  change (perimeterVolume E x r)^(1/p)≤ perimeterIsoperimetricC d*Q
  refine Hreal.trans ?_
  unfold perimeterIsoperimetricC
  calc
    _ ≤ max 1 ((bvSobolevConstant d)^(1/p)).toReal*(3*(d:ℝ)*Q):=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _=_:=by ring

end
end R136

end

/-! ## R136.PerimeterDiniGrowth -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma bvSobolevExponent_inv {d:ℕ} (hd:2≤ d):
    1/bvSobolevExponent d=((d:ℝ)-1)/d:=by
  rw [bvSobolevExponent_eq hd]
  have hd1: (1:ℝ)< d:=by exact_mod_cast (show 1< d by omega)
  have hd0: (d:ℝ)≠0:=by linarith
  have hd2: (d:ℝ)-1≠0:=by linarith
  field_simp [hd0,hd2]

/-- Dini-barrier integration: a positive continuous volume function with
right short-increment lower growth m^{(d-1)/d} ≤ C Δm/h grows at least
like the dth power of radius. The proof uses polynomial barriers and
the ordinary differentiability of that barrier, avoiding an assumed
absolute-continuity fundamental theorem. -/
theorem perimeter_dini_barrier {d:ℕ} (hd:2≤ d) {C:ℝ} (hC:0< C)
    (m:ℝ→ℝ) {a b:ℝ} (hab:a≤ b)
    (hm:ContinuousOn m (Icc a b)) (hP:∀ t∈Icc a b,0 < m t)
    (hGrow:∀ t∈Ico a b,∃ ε:ℝ,0<ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      (m t)^(((d:ℝ)-1)/d)≤ C*(m (t+h)-m t)/h):
    ((b-a)/(2*(d:ℝ)*C))^d ≤ m b:=by
  classical
  let K:ℝ:=2*(d:ℝ)*C
  have hK:0< K:=mul_pos (mul_pos (by norm_num) (by exact_mod_cast (show 0< d by omega))) hC
  let P:=fun t:ℝ=>((t-a)/K)^d
  have hPC:Continuous P:=by unfold P;fun_prop
  let S:=Icc a b∩{t|P t ≤ m t}
  have hS:IsClosed S:=isClosed_Icc.isClosed_le hPC.continuousOn hm
  have hSc:IsCompact S:=isCompact_Icc.of_isClosed_subset hS inter_subset_left
  have hA:a∈S:=by
    refine ⟨⟨le_rfl,hab⟩,?_⟩
    change ((a-a)/K)^d≤ m a
    rw [_root_.sub_self,zero_div,zero_pow (show d≠0 by omega)]
    exact (hP a ⟨le_rfl,hab⟩).le
  obtain ⟨t,ht,hGreat⟩:=hSc.exists_isGreatest ⟨a,hA⟩
  have htB:t≤ b:=ht.1.2
  suffices t=b by subst t;exact ht.2
  by_contra htne
  have htb:t< b:=lt_of_le_of_ne htB htne
  have htA:a≤ t:=ht.1.1
  have hCont:ContinuousWithinAt (fun s=>m s-P s) (Icc a b) t:=
    (hm t ht.1).sub hPC.continuousAt.continuousWithinAt
  by_cases hStrict:P t < m t
  · have hNear:=hCont.tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hStrict))
    rw [eventually_nhdsWithin_iff] at hNear
    obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp hNear
    let s:=t+min ε (b-t)/2
    have hs:t< s:=lt_add_of_pos_right _ (div_pos (lt_min hε (sub_pos.mpr htb)) (by norm_num))
    have hsB:s≤ b:=by unfold s;linarith [min_le_right ε (b-t)]
    have hsA:a≤ s:=htA.trans hs.le
    have hN:s∈ball t ε:=by
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.le)]
      unfold s
      linarith [min_le_left ε (b-t)]
    have hS':s∈S:=⟨⟨hsA,hsB⟩,(sub_nonneg.mp (hE hN ⟨hsA,hsB⟩).le)⟩
    exact not_le_of_gt hs (hGreat hS')
  · have hEq:P t=m t:=le_antisymm ht.2 (le_of_not_gt hStrict)
    have hta:a< t:=by
      by_contra! hnon
      have he:t=a:=le_antisymm hnon htA
      rw [he] at hEq
      change ((a-a)/K)^d=m a at hEq
      rw [_root_.sub_self,zero_div,zero_pow (show d≠0 by omega)] at hEq
      exact (hP a ⟨le_rfl,hab⟩).ne' hEq.symm
    let F:ℝ:=((t-a)/K)^(d-1)
    have hF:0< F:=pow_pos (div_pos (sub_pos.mpr hta) hK) _
    have hq:((m t)^(((d:ℝ)-1)/d))=F:=by
      rw [←hEq]
      change (((t-a)/K)^d)^(((d:ℝ)-1)/d)=((t-a)/K)^(d-1)
      rw [←Real.rpow_natCast_mul (div_nonneg (sub_nonneg.mpr htA) hK.le)]
      have hd0:(d:ℝ)≠0:=by positivity
      rw [show (d:ℝ)*(((d:ℝ)-1)/d)=((d:ℝ)-1) by field_simp [hd0],
        show (d:ℝ)-1=((d-1:ℕ):ℝ) by rw [Nat.cast_sub (show 1≤ d by omega)];norm_num,Real.rpow_natCast]
    have hDer:HasDerivAt P (F/(2*C)) t:=by
      have H:=((hasDerivAt_id t).sub_const a |>.div_const K).pow d
      convert H using 1
      · funext z; unfold P; simp only [Pi.pow_apply,id_eq]
      · unfold F K
        simp only [id_eq]
        field_simp [(show (d:ℝ)≠0 by positivity),hC.ne'] <;> ring
    have hDT:=hDer.tendsto_slope_zero_right
    have hL:F/(2*C)< F/C:=by
      have hF':0< F/C:=div_pos hF hC
      rw [show F/(2*C)=F/C/2 by ring]
      linarith
    obtain ⟨δ,hδ,hSlope⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hDT.eventually (Iio_mem_nhds hL))
    obtain ⟨ε,hε,hG⟩:=hGrow t ⟨htA,htb⟩
    let h:=min δ (min ε (b-t))/2
    have hpos:0< h:=by unfold h;exact div_pos (lt_min hδ (lt_min hε (sub_pos.mpr htb))) (by norm_num)
    have hdlt:h<δ:=by unfold h;linarith [min_le_left δ (min ε (b-t)),show 0<δ from hδ]
    have helt:h<ε:=by unfold h;linarith [min_le_right δ (min ε (b-t)),min_le_left ε (b-t)]
    have hbnd:t+h≤ b:=by unfold h;linarith [min_le_right δ (min ε (b-t)),min_le_right ε (b-t)]
    have hG':=hG h hpos helt
    rw [hq] at hG'
    have hP':(P (t+h)-P t)/h< F/C:=by
      have H:=hSlope ⟨hpos,hdlt⟩
      change h⁻¹ • (P (t+h)-P t)< F/C at H
      simpa only [smul_eq_mul,←div_eq_mul_inv,mul_comm] using H
    have hP'':P (t+h)-P t< F/C*h:=(div_lt_iff₀ hpos).mp hP'
    have hG'':F*h≤ C*(m (t+h)-m t):=(le_div_iff₀ hpos).mp hG'
    have hG''':F/C*h ≤ m (t+h)-m t:=by
      rw [div_mul_eq_mul_div,div_le_iff₀ hC]
      nlinarith
    have hs:t+h∈S:=⟨⟨htA.trans (le_add_of_nonneg_right hpos.le),hbnd⟩,by change P (t+h) ≤ m (t+h);linarith⟩
    exact not_le_of_gt (lt_add_of_pos_right t hpos) (hGreat hs)

end
end R136

end

/-! ## R136.PerimeterPolarFlux -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2100000

lemma closedBall_mass_right_double {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (x:BVSpace d) {r:ℝ} (hPos:0<μ (closedBall x r)):
    ∃ ε:ℝ,0<ε ∧ ∀ h : ℝ, 0 < h → h < ε →μ (closedBall x (r+h))≤2*μ (closedBall x r):=by
  let s (k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hs (k:ℕ):0< s k:=by unfold s;positivity
  let F (k:ℕ):Set (BVSpace d):=closedBall x (r+s k)
  have hF:Antitone F:=by
    intro m n hmn
    apply closedBall_subset_closedBall
    unfold s
    gcongr
  have hInter:(⋂ k,F k)=closedBall x r:=by
    ext y
    constructor
    · intro hy
      change dist y x≤ r
      by_contra! h
      obtain ⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr h)
      have hY:dist y x≤ r+s k:=mem_iInter.mp hy k
      change 1/((k:ℝ)+1)< dist y x-r at hk
      unfold s at hY
      linarith
    · intro hy
      exact mem_iInter.mpr (fun k=>closedBall_subset_closedBall (le_add_of_nonneg_right (hs k).le) hy)
  have hT:=tendsto_measure_iInter_atTop (μ:=μ) (fun k=>(measurableSet_closedBall (x:=x) (ε:=r+s k)).nullMeasurableSet) hF
    ⟨0,measure_ne_top _ _⟩
  rw [hInter] at hT
  have hLt:μ (closedBall x r)<2*μ (closedBall x r):=by
    conv_lhs => rw [←one_mul (μ (closedBall x r))]
    simpa only [mul_comm] using ENNReal.mul_lt_mul_right hPos.ne' (measure_ne_top _ _) (by norm_num : (1:ℝ≥0∞)<2)
  obtain ⟨k,hk⟩:=(hT.eventually (Iio_mem_nhds hLt)).exists
  refine ⟨s k,hs k,?_⟩
  intro h hh hε
  exact (measure_mono (closedBall_subset_closedBall (add_le_add_right hε.le _))).trans hk.le

/-- At actual variation-typical points the integral of the polar error over
every sufficiently small closed ball is at most one quarter of its mass.
This is differentiation of the genuine polar field against its measure. -/
theorem polar_reduced_orientation_ae {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass, ‖G.polar x‖=1 ∧ (∀ r : ℝ, 0 < r → 0 < G.mass (closedBall x r)) ∧
      ∃ρ:ℝ,0<ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
        (∫ y in closedBall x r,‖G.polar y-G.polar x‖ ∂G.mass)≤
          (G.mass (closedBall x r)).toReal/4:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H:=VitaliFamily.ae_tendsto_lintegral_enorm_sub_div_of_integrable
    (Besicovitch.vitaliFamily G.mass) (polarGradient_integrable G)
  filter_upwards [H,G.polar_unit,ae_all_ball_mass_pos G.mass] with x hx hUnit hMass
  have hT:Tendsto (fun r:ℝ=>(∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)/G.mass (closedBall x r)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [ofReal_norm,Function.comp_def] using hx.comp (Besicovitch.tendsto_filterAt G.mass x)
  obtain ⟨ρ,hρ,hE⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hT.eventually (Iio_mem_nhds (show 0<(1/4:ℝ≥0∞) by norm_num)))
  refine ⟨hUnit,fun r hr=>(hMass r hr).trans_le (measure_mono ball_subset_closedBall),ρ,hρ,?_⟩
  intro r hr hR
  have hμ:G.mass (closedBall x r)≠0:=((hMass r hr).trans_le (measure_mono ball_subset_closedBall)).ne'
  have hI:Integrable (fun y=>‖G.polar y-G.polar x‖) (G.mass.restrict (closedBall x r)):=
    ((polarGradient_integrable G).sub (integrable_const _)).norm.integrableOn
  have HH: (∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)≤
      (1/4:ℝ≥0∞)*G.mass (closedBall x r):=
    (ENNReal.div_le_iff_le_mul (Or.inl hμ) (Or.inl (measure_ne_top _ _))).mp (hE ⟨hr,hR⟩).le
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _)] at HH
  have Hreal:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) HH
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_ofNat] at Hreal
  linarith

/-- The true directional flux of an annular test against the polar gradient
has a positive lower bound when the polar direction is nearly constant
on the outer ball. Only the actual variation measure and polar integrals
enter, no unproved Gauss–Green formula. -/
theorem annular_polar_flux_lower {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x e:BVSpace d) (he:‖e‖=1) {r h:ℝ} (hr:0< r) (hh:0< h)
    (hError:(∫ y in closedBall x (r+h),‖G.polar y-e‖ ∂G.mass)≤
      (G.mass (closedBall x (r+h))).toReal/4)
    (hDouble:G.mass (closedBall x (r+h))≤2*G.mass (closedBall x r)):
    (G.mass (closedBall x r)).toReal/2≤
      annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let φ:=annularCutoff x r h
  let A:=closedBall x r
  let B:=closedBall x (r+h)
  let D:=fun y=>‖G.polar y-e‖
  let P:=fun y=>@inner ℝ _ _ (G.polar y) e
  have hD:Integrable D G.mass:=((polarGradient_integrable G).sub (integrable_const _)).norm
  have hI:Integrable (fun y=>φ y*P y) G.mass:=
    polar_test_integrable G φ (annularCutoff_smooth x r h).continuous (annularCutoff_compact x hr hh) e
  have hJ:Integrable (fun y=>A.indicator (fun _=>(1:ℝ)) y-B.indicator D y) G.mass:=
    ((integrable_const _).indicator measurableSet_closedBall).sub (hD.indicator measurableSet_closedBall)
  have hP (y:BVSpace d):1-D y≤ P y:=by
    have H:=abs_real_inner_le_norm (G.polar y-e) e
    rw [he,mul_one,inner_sub_left,real_inner_self_eq_norm_sq,he,one_pow] at H
    unfold D P
    linarith [neg_abs_le (@inner ℝ _ _ (G.polar y) e-1)]
  have hPoint (y:BVSpace d):A.indicator (fun _=>(1:ℝ)) y-B.indicator D y≤φ y*P y:=by
    by_cases hy:y∈A
    · have hyB:y∈B:=closedBall_subset_closedBall (le_add_of_nonneg_right hh.le) hy
      rw [indicator_of_mem hy,indicator_of_mem hyB,show φ y=1 from annularCutoff_one x hr hh hy,one_mul]
      exact hP y
    · rw [indicator_of_notMem hy]
      by_cases hyB:y∈B
      · rw [indicator_of_mem hyB,_root_.zero_sub]
        have hφ:=annularCutoff_range x r h y
        have HD:0≤ D y:=norm_nonneg _
        have H:=mul_le_mul_of_nonneg_left (hP y) hφ.1
        have H2:=mul_le_mul_of_nonneg_right hφ.2 HD
        have hφ0:0≤φ y:=hφ.1
        have hφ1:φ y≤1:=hφ.2
        change φ y*(1-D y)≤φ y*P y at H
        change φ y*D y≤1*D y at H2
        nlinarith
      · rw [indicator_of_notMem hyB,_root_.zero_sub,show φ y=0 from annularCutoff_zero x hr hh (fun hy'=>hyB (ball_subset_closedBall hy')),zero_mul];norm_num
  have hLower:=integral_mono hJ hI hPoint
  rw [integral_sub ((integrable_const _).indicator measurableSet_closedBall) (hD.indicator measurableSet_closedBall),
    integral_indicator measurableSet_closedBall,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one,
    integral_indicator measurableSet_closedBall] at hLower
  have hDoubleR:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hDouble
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hDoubleR
  have H:=G.ibp φ (annularCutoff_smooth x r h) (annularCutoff_compact x hr hh) (subset_univ _) e
  have hBound:=indicator_annular_action_bound hE x hr hh e
  rw [he,mul_one] at hBound
  have hAbs: |∫ y,setIndicator E y*fderiv ℝ φ y e|≤∫ y,|setIndicator E y*fderiv ℝ φ y e|:=by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun y=>setIndicator E y*fderiv ℝ φ y e))
  have hUp:(∫ y,φ y*P y ∂G.mass)≤ annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r):=by
    rw [←H]
    exact (neg_le_abs _).trans (hAbs.trans hBound)
  change (G.mass (closedBall x r)).toReal-(∫ y in closedBall x (r+h),‖G.polar y-e‖ ∂G.mass)≤∫ y,φ y*P y ∂G.mass at hLower
  linarith

end
end R136

end

/-! ## R136.PerimeterSupport -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma setIndicator_complement {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d):
    setIndicator Eᶜ x=1-setIndicator E x:=by
  unfold setIndicator
  by_cases hx:x∈E <;> simp [hx]

def complementPerimeterPolar {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):PolarGradient univ (setIndicator Eᶜ):=
  let H:=negativePolar (subtractConstantPolar (setIndicator_localIntegrable hE) G 1)
  let he: (fun x=> -(setIndicator E x-1))=setIndicator Eᶜ:=by
    funext x
    rw [setIndicator_complement]
    ring
  polarGradient_ae_congr H (Eventually.of_forall fun x=>congrFun he x)

lemma complementPerimeterPolar_mass {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):(complementPerimeterPolar hE G).mass=G.mass:=rfl
lemma complementPerimeterPolar_field {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):(complementPerimeterPolar hE G).polar=fun y=>-G.polar y:=rfl

/-- A true nonzero perimeter ball must contain positive Lebesgue measure of
both phases. This uses actual distributional locality at constant values. -/
theorem perimeter_support_both_phases {d:ℕ} [Nonempty (Fin d)]
    {E:Set (BVSpace d)} (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x:BVSpace d) {r:ℝ} (hr:0< r) (hG:0< G.mass (ball x r)):
    0< perimeterVolume E x r:=by
  have hV:volume (E∩ball x r)≠⊤:=((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  apply ENNReal.toReal_pos ?_ hV
  intro hZero
  have hS:∀ y∈ball x r,strongApproxValue (setIndicator E) y 0:=by
    intro y hy
    obtain ⟨ε,hε,hSub⟩:=Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hy)
    unfold strongApproxValue
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    symm
    simp_rw [sub_zero]
    have hSub':ball y s∩E⊆E∩ball x r:=fun z hz=>⟨hz.2,hSub (ball_subset_ball hs.2.le hz.1)⟩
    have hEs:volume (ball y s∩E)=0:=measure_mono_null hSub' hZero
    have hh:∀z,|setIndicator E z|=setIndicator E z:=fun z=>abs_of_nonneg (setIndicator_bounds E z).1
    simp_rw [hh]
    rw [indicator_posAvg_density hE y s,hEs,ENNReal.zero_div]
  exact hG.ne' (actualBV_mass_zero_strongLevel (setIndicator_localIntegrable hE) G measurableSet_ball hS)

lemma perimeter_support_complement_positive {d:ℕ} [Nonempty (Fin d)]
    {E:Set (BVSpace d)} (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x:BVSpace d) {r:ℝ} (hr:0< r) (hG:0< G.mass (ball x r)):
    0< perimeterVolume Eᶜ x r:=
  perimeter_support_both_phases hE.compl (complementPerimeterPolar hE G) x hr hG

lemma perimeterVolume_le_ball {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) (r:ℝ):
    perimeterVolume E x r≤(volume (ball x r)).toReal:=
  ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)

lemma perimeterVolume_tendsto_zero {d:ℕ} [Nonempty (Fin d)] (E:Set (BVSpace d)) (x:BVSpace d):
    Tendsto (perimeterVolume E x) (𝓝[>] 0) (𝓝 0):=by
  have hd:0< d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  have H:Tendsto (fun r:ℝ=>r^d*(unitVolume d).toReal) (𝓝[>] 0) (𝓝 0):=by
    have HC:Continuous (fun r:ℝ=>r^d*(unitVolume d).toReal):=by fun_prop
    have H':ContinuousWithinAt (fun r:ℝ=>r^d*(unitVolume d).toReal) (Ioi 0) 0:=HC.continuousAt.continuousWithinAt
    simpa [zero_pow hd.ne'] using H'.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun r=>perimeterVolume_nonneg E x r) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have HH:=perimeterVolume_le_ball E x r
  rw [volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (show 0≤ r from hr.le) _)] at HH
  exact HH

lemma perimeterVolume_radius_continuousOn {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (x:BVSpace d):ContinuousOn (perimeterVolume E x) (Ioi 0):=by
  have H:=realBallMean_radius_continuousOn (setIndicator_localIntegrable hE) x
  have hV:ContinuousOn (fun r:ℝ=>(volume (ball x r)).toReal) (Ioi 0):=by
    intro r hr
    have HC:ContinuousAt ENNReal.toReal (volume (ball x r)):=ENNReal.continuousAt_toReal measure_ball_lt_top.ne
    exact (HC.comp (f:=fun s:ℝ=>volume (ball x s)) (volume_ball_continuousAt x hr)).continuousWithinAt
  apply (H.mul hV).congr
  intro r hr
  have hV':(volume (ball x r)).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos volume _ hr).ne',measure_ball_lt_top.ne⟩
  change (volume (E∩ball x r)).toReal=(volume (ball x r)).toReal⁻¹*(∫ y in ball x r,E.indicator (fun _=>(1:ℝ)) y)*(volume (ball x r)).toReal
  rw [integral_indicator hE,integral_const,smul_eq_mul,Measure.real_def,
    Measure.restrict_apply_univ,Measure.restrict_apply hE]
  change (volume (E∩ball x r)).toReal=(volume (ball x r)).toReal⁻¹*((volume (E∩ball x r)).toReal*1)*(volume (ball x r)).toReal
  field_simp [hV']

end
end R136

end

/-! ## R136.PerimeterDensityBounds -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def perimeterGrowthC (d:ℕ):ℝ:=5*perimeterIsoperimetricC d*annularCutoffC
lemma perimeterGrowthC_pos {d:ℕ} (hd:2≤ d):0< perimeterGrowthC d:=
  mul_pos (mul_pos (by norm_num) (perimeterIsoperimetricC_pos hd)) annularCutoffC_pos

def perimeterLowerPhaseC (d:ℕ):ℝ:=(1/(4*(d:ℝ)*perimeterGrowthC d))^d
lemma perimeterLowerPhaseC_pos {d:ℕ} (hd:2≤ d):0< perimeterLowerPhaseC d:=by
  unfold perimeterLowerPhaseC
  exact pow_pos (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (by exact_mod_cast (show 0< d by omega))) (perimeterGrowthC_pos hd))) _

def perimeterUpperMassC (d:ℕ):ℝ:=
  2*annularCutoffC*(d:ℝ)*(2:ℝ)^(d-1)*(unitVolume d).toReal
lemma perimeterUpperMassC_pos {d:ℕ} (hd:2≤ d):0< perimeterUpperMassC d:=by
  have hV:0<(unitVolume d).toReal:=ENNReal.toReal_pos (unitVolume_pos d).ne' (unitVolume_ne_top d)
  have hD:0<(d:ℝ):=by exact_mod_cast (show 0< d by omega)
  unfold perimeterUpperMassC
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) annularCutoffC_pos) hD) (pow_pos (by norm_num) _)) hV

lemma perimeterVolume_increment_bound {d:ℕ} [Nonempty (Fin d)]
    {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d) {r h:ℝ}
    (hr:0< r) (hh:0< h) (hhr:h≤ r):
    perimeterVolume E x (r+h)-perimeterVolume E x r≤
      (unitVolume d).toReal*h*(d:ℝ)*(2*r)^(d-1):=by
  have hA:perimeterVolume E x (r+h)-perimeterVolume E x r≤
      perimeterVolume univ x (r+h)-perimeterVolume univ x r:=by
    rw [←perimeterVolume_shell_measure hE x hr hh,←perimeterVolume_shell_measure MeasurableSet.univ x hr hh]
    exact ENNReal.toReal_mono ((measure_mono (show (Set.univ ∩ (closedBall x (r+h)\ball x r))⊆closedBall x (r+h) from fun y hy=>hy.2.1)).trans_lt measure_closedBall_lt_top).ne
      (measure_mono (inter_subset_inter_left _ (subset_univ _)))
  refine hA.trans ?_
  unfold perimeterVolume
  simp only [univ_inter]
  rw [volume_ball_scale x (by positivity:r+h>0),volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  have hPow: (r+h)^d-r^d≤ h*(d:ℝ)*(2*r)^(d-1):=by
    have H:=abs_pow_sub_pow_le (a:=r+h) (b:=r) (n:=d)
    rw [add_sub_cancel_left,abs_of_pos hh,abs_of_pos hr,abs_of_pos (add_pos hr hh),
      max_eq_left (by linarith:r≤ r+h)] at H
    refine (le_abs_self _).trans (H.trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity:r+h≥0) (by linarith) _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hPow (ENNReal.toReal_nonneg (a:=unitVolume d))]

/-- True finite-perimeter density estimates at a point with all-small-ball
polar orientation. All radius quantifiers are retained, not subsequential
or conditional on density estimates. -/
theorem perimeter_density_of_reduced_orientation {d:ℕ} (hd:2≤ d)
    {E:Set (BVSpace d)} (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x e:BVSpace d) (he:‖e‖=1) {ρ:ℝ} (hρ:0<ρ)
    (hMass:∀ r : ℝ, 0 < r → 0 < G.mass (closedBall x r))
    (hOri:∀ r : ℝ, 0 < r → r < ρ →(∫ y in closedBall x r,‖G.polar y-e‖ ∂G.mass)≤
      (G.mass (closedBall x r)).toReal/4):
    ∀ r : ℝ, 0 < r → r < ρ →
      perimeterLowerPhaseC d*r^d ≤ perimeterVolume E x r ∧
      perimeterLowerPhaseC d*r^d ≤ perimeterVolume Eᶜ x r ∧
      (G.mass (closedBall x r)).toReal ≤ perimeterUpperMassC d*r^(d-1):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hOpen (r:ℝ) (hr:0< r):0< G.mass (ball x r):=
    (hMass (r/2) (by positivity)).trans_le (measure_mono (closedBall_subset_ball (by linarith)))
  have hGrowth (t:ℝ) (ht:0< t) (htR:t<ρ):
      ∃ ε:ℝ,0<ε ∧ ∀ h : ℝ, 0 < h → h < ε →
        (perimeterVolume E x t)^(((d:ℝ)-1)/d) ≤ perimeterGrowthC d*
          (perimeterVolume E x (t+h)-perimeterVolume E x t)/h:=by
    obtain ⟨δ,hδ,hδD⟩:=closedBall_mass_right_double G.mass x (hMass t ht)
    refine ⟨min δ (ρ-t),lt_min hδ (sub_pos.mpr htR),?_⟩
    intro h hh hε
    have hDouble:=hδD h hh (hε.trans_le (min_le_left _ _))
    have hO:=hOri (t+h) (by positivity) (by linarith [hε.trans_le (min_le_right δ (ρ-t))])
    have hFlux:=annular_polar_flux_lower hE G x e he ht hh hO hDouble
    have hDR:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hDouble
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hDR
    have hIso:=perimeter_isoperimetric_with_shell hd hE G x ht hh
    rw [bvSobolevExponent_inv hd] at hIso
    unfold perimeterGrowthC
    have H: (G.mass (closedBall x (t+h))).toReal+
      annularCutoffC/h*(perimeterVolume E x (t+h)-perimeterVolume E x t)≤
        5*(annularCutoffC/h*(perimeterVolume E x (t+h)-perimeterVolume E x t)):=by linarith
    refine hIso.trans ((mul_le_mul_of_nonneg_left H (perimeterIsoperimetricC_pos hd).le).trans_eq ?_)
    ring
  have hOne (r:ℝ) (hr:0< r) (hrR:r<ρ):perimeterLowerPhaseC d*r^d ≤ perimeterVolume E x r:=by
    have hA: (r/2:ℝ)≤ r:=by linarith
    have hCont:ContinuousOn (perimeterVolume E x) (Icc (r/2) r):=
      (perimeterVolume_radius_continuousOn hE x).mono (fun t ht=>by exact (show 0< r/2 by positivity).trans_le ht.1)
    have H:=perimeter_dini_barrier hd (perimeterGrowthC_pos hd) (perimeterVolume E x) hA hCont
      (fun t ht=>perimeter_support_both_phases hE G x (show 0< t from (show 0< r/2 by positivity).trans_le ht.1)
        (hOpen t ((show 0< r/2 by positivity).trans_le ht.1)))
      (fun t ht=>hGrowth t ((show 0< r/2 by positivity).trans_le ht.1) (ht.2.trans hrR))
    convert H using 1
    unfold perimeterLowerPhaseC
    rw [←mul_pow]
    congr 1
    ring
  intro r hr hrR
  refine ⟨hOne r hr hrR,?_,?_⟩
  · let Gc:=complementPerimeterPolar hE G
    have hGrowthC (t:ℝ) (ht:0< t) (htR:t<ρ):
        ∃ ε:ℝ,0<ε ∧ ∀ h : ℝ, 0 < h → h < ε →
          (perimeterVolume Eᶜ x t)^(((d:ℝ)-1)/d) ≤ perimeterGrowthC d*
            (perimeterVolume Eᶜ x (t+h)-perimeterVolume Eᶜ x t)/h:=by
      obtain ⟨δ,hδ,hδD⟩:=closedBall_mass_right_double G.mass x (hMass t ht)
      refine ⟨min δ (ρ-t),lt_min hδ (sub_pos.mpr htR),?_⟩
      intro h hh hε
      have hDouble:=hδD h hh (hε.trans_le (min_le_left _ _))
      have hO:=hOri (t+h) (by positivity) (by linarith [hε.trans_le (min_le_right δ (ρ-t))])
      have hO':(∫ y in closedBall x (t+h),‖Gc.polar y-(-e)‖ ∂Gc.mass)≤
          (Gc.mass (closedBall x (t+h))).toReal/4:=by
        change (∫ y in closedBall x (t+h),‖-G.polar y-(-e)‖ ∂G.mass)≤_
        have heq:(fun y:BVSpace d=>‖-G.polar y-(-e)‖)=(fun y=>‖G.polar y-e‖):=by
          funext y
          rw [show -G.polar y-(-e)=-(G.polar y-e) by abel,norm_neg]
        rw [heq]
        exact hO
      have hFlux:=annular_polar_flux_lower hE.compl Gc x (-e) (by simpa using he) ht hh hO' hDouble
      have hDR:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hDouble
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hDR
      have hIso:=perimeter_isoperimetric_with_shell hd hE.compl Gc x ht hh
      rw [bvSobolevExponent_inv hd] at hIso
      unfold perimeterGrowthC
      have H: (Gc.mass (closedBall x (t+h))).toReal+
        annularCutoffC/h*(perimeterVolume Eᶜ x (t+h)-perimeterVolume Eᶜ x t)≤
          5*(annularCutoffC/h*(perimeterVolume Eᶜ x (t+h)-perimeterVolume Eᶜ x t)):=by
        change (G.mass (closedBall x (t+h))).toReal+_≤_
        change (G.mass (closedBall x t)).toReal/2≤_ at hFlux
        linarith
      refine hIso.trans ((mul_le_mul_of_nonneg_left H (perimeterIsoperimetricC_pos hd).le).trans_eq ?_)
      ring
    have hA: (r/2:ℝ)≤ r:=by linarith
    have hCont:ContinuousOn (perimeterVolume Eᶜ x) (Icc (r/2) r):=
      (perimeterVolume_radius_continuousOn hE.compl x).mono (fun t ht=>by exact (show 0< r/2 by positivity).trans_le ht.1)
    have H:=perimeter_dini_barrier hd (perimeterGrowthC_pos hd) (perimeterVolume Eᶜ x) hA hCont
      (fun t ht=>perimeter_support_complement_positive hE G x (show 0< t from (show 0< r/2 by positivity).trans_le ht.1)
        (hOpen t ((show 0< r/2 by positivity).trans_le ht.1)))
      (fun t ht=>hGrowthC t ((show 0< r/2 by positivity).trans_le ht.1) (ht.2.trans hrR))
    convert H using 1
    unfold perimeterLowerPhaseC
    rw [←mul_pow]
    congr 1
    ring
  · obtain ⟨δ,hδ,hδD⟩:=closedBall_mass_right_double G.mass x (hMass r hr)
    let h:=min δ (min (ρ-r) r)/2
    have hh:0< h:=div_pos (lt_min hδ (lt_min (sub_pos.mpr hrR) hr)) (by norm_num)
    have hδh:h<δ:=by unfold h;linarith [min_le_left δ (min (ρ-r) r)]
    have hρh:r+h<ρ:=by unfold h;linarith [min_le_right δ (min (ρ-r) r),min_le_left (ρ-r) r]
    have hhr:h≤ r:=by unfold h;linarith [min_le_right δ (min (ρ-r) r),min_le_right (ρ-r) r]
    have H:=annular_polar_flux_lower hE G x e he hr hh (hOri (r+h) (by positivity) hρh) (hδD h hh hδh)
    have HV:=perimeterVolume_increment_bound hE x hr hh hhr
    have HH:=H.trans (mul_le_mul_of_nonneg_left HV (div_nonneg annularCutoffC_pos.le hh.le))
    have heq:annularCutoffC/h*((unitVolume d).toReal*h*(d:ℝ)*(2*r)^(d-1))=
      perimeterUpperMassC d*r^(d-1)/2:=by
      unfold perimeterUpperMassC
      rw [mul_pow]
      field_simp [hh.ne'] <;> ring
    rw [heq] at HH
    linarith

/-- Uniform positive volume fractions on both phases and finite upper
perimeter density at actual perimeter-almost every point, at all
sufficiently small radii. This is the substantive density component of
the finite-perimeter structure theorem. -/
theorem perimeter_density_ae {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E)):
    ∀ᵐ x ∂G.mass,∃ ρ:ℝ,0<ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      perimeterLowerPhaseC d*r^d ≤ perimeterVolume E x r ∧
      perimeterLowerPhaseC d*r^d ≤ perimeterVolume Eᶜ x r ∧
      (G.mass (closedBall x r)).toReal ≤ perimeterUpperMassC d*r^(d-1):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  filter_upwards [polar_reduced_orientation_ae G] with x hx
  obtain ⟨he,hMass,ρ,hρ,hOri⟩:=hx
  exact ⟨ρ,hρ,perimeter_density_of_reduced_orientation hd hE G x (G.polar x) he hρ hMass hOri⟩

end
end R136

end

/-! ## R136.AxialIndicatorLimit -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- A local L1 limit of actual indicator functions is an indicator almost
everywhere. This is a direct distance-to-{0,1} argument, without weak
compactness or a preexisting finite-perimeter theorem. -/
lemma actual_indicator_L1_limit {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hDf:volume D<⊤)
    (hu:IntegrableOn u D volume) (hus:∀ j,IntegrableOn (us j) D volume)
    (h01:∀ j y,us j y=0∨us j y=1)
    (hT:Tendsto (fun j=>∫ y in D,‖us j y-u y‖) atTop (𝓝 0)):
    ∀ᵐ y ∂volume.restrict D,u y=0∨u y=1:=by
  let μ:=volume.restrict D
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact hDf⟩
  let err:=fun y=>min |u y| |u y-1|
  have hE:Integrable err μ:=by
    apply hu.abs.mono' ((hu.aestronglyMeasurable.aemeasurable.abs).min
      ((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs)).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    change ‖min |u y| |u y-1|‖≤|u y|
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))]
    exact min_le_left _ _
  have hN:∀ y,0≤ err y:=fun _=>le_min (abs_nonneg _) (abs_nonneg _)
  have hB(j:ℕ):(∫ y,err y ∂μ)≤∫ y,‖us j y-u y‖ ∂μ:=by
    apply integral_mono hE ((hus j).sub hu).norm
    intro y
    change min |u y| |u y-1|≤‖us j y-u y‖
    rcases h01 j y with h|h
    · rw [h,_root_.zero_sub,norm_neg,Real.norm_eq_abs];exact min_le_left _ _
    · rw [h,Real.norm_eq_abs,abs_sub_comm 1];exact min_le_right _ _
  have hZero:(∫ y,err y ∂μ)=0:=le_antisymm (ge_of_tendsto' hT hB) (integral_nonneg hN)
  have hAe:err=ᵐ[μ](fun _=>0):=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hN) hE).mp hZero
  filter_upwards [hAe] with y hy
  have H:=min_eq_iff.mp hy
  rcases H with H|H
  · exact Or.inl (abs_eq_zero.mp H.1)
  · exact Or.inr (sub_eq_zero.mp (abs_eq_zero.mp H.1))

/-- Exact actual strong phase information at every inner ball identifies
the unique centered halfspace among all monotone axial indicator profiles. -/
theorem axial_indicator_centered_halfspace {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) {R:ℝ} (hR:0< R) (e:BVSpace d) (he:‖e‖=1)
    (hAx:AxialDistribution (ball 0 R) u e)
    (h01:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) R),u y=0∨u y=1)
    (hPos:∀ s:ℝ,0< s→s< R→0<∫ y in ball (0:BVSpace d) s,u y)
    (hNeg:∀ s:ℝ,0< s→s< R→0<∫ y in ball (0:BVSpace d) s,(1-u y)):
    ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) R),u y=setIndicator (highHalf 0 e) y:=by
  obtain ⟨F,hF,hEq⟩:=axialDistribution_monotone_profile hu R e he hAx
  have points(s:ℝ) (hs:0< s) (hsR:s< R):
      (∃ y∈ball (0:BVSpace d) s,u y=1 ∧ u y=F (@inner ℝ _ _ e y)) ∧
      (∃ y∈ball (0:BVSpace d) s,u y=0 ∧ u y=F (@inner ℝ _ _ e y)):=by
    have hA:=ae_mono (Measure.restrict_mono (ball_subset_ball hsR.le) (le_refl _)) h01
    have hB:=ae_mono (Measure.restrict_mono (ball_subset_ball hsR.le) (le_refl _)) hEq
    have hY:=ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=s))
    constructor
    · by_contra! h
      have hZ:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) s),u y=0:=by
        filter_upwards [hA,hB,hY] with y hy hE hyS
        rcases hy with h0|h1
        · exact h0
        · exfalso;exact h y hyS h1 hE
      have H:∫ y in ball (0:BVSpace d) s,u y=∫ y in ball (0:BVSpace d) s,(0:ℝ):=integral_congr_ae hZ
      rw [integral_zero] at H
      exact (hPos s hs hsR).ne' H
    · by_contra! h
      have hZ:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) s),1-u y=0:=by
        filter_upwards [hA,hB,hY] with y hy hE hyS
        rcases hy with h0|h1
        · exfalso;exact h y hyS h0 hE
        · rw [h1,_root_.sub_self]
      have H:∫ y in ball (0:BVSpace d) s,(1-u y)=∫ y in ball (0:BVSpace d) s,(0:ℝ):=integral_congr_ae hZ
      rw [integral_zero] at H
      exact (hNeg s hs hsR).ne' H
  have hHyper:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) R),@inner ℝ _ _ e y≠0:=by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa using axial_hyperplane_null e he 0
  filter_upwards [h01,hEq,hHyper,ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=R))]
    with y hy hEqy hNz hyB
  let t:=@inner ℝ _ _ e y
  have ht:t∈Ioo (-R) R:=axialCoord_mem e he hyB
  have hH:y∈highHalf (0:BVSpace d) e↔0< t:=by
    change 0<@inner ℝ _ _ (y-0) e↔0<@inner ℝ _ _ e y
    rw [_root_.sub_zero,real_inner_comm]
  unfold setIndicator
  by_cases h:y∈highHalf (0:BVSpace d) e
  · rw [indicator_of_mem h]
    have hT:=hH.mp h
    obtain ⟨⟨z,hz,hz1,hzF⟩,_⟩:=points (t/2) (by positivity) (by linarith [ht.2])
    have hzR:z∈ball (0:BVSpace d) R:=ball_subset_ball (by linarith [ht.2]) hz
    have hzT:@inner ℝ _ _ e z< t:=(axialCoord_mem e he hz).2.trans (by linarith)
    have H:=hF (axialCoord_mem e he hzR) ht hzT.le
    rw [←hEqy,←hzF,hz1] at H
    exact hy.resolve_left (by intro h0;rw [h0] at H;norm_num at H)
  · rw [indicator_of_notMem h]
    have hT:t<0:=lt_of_le_of_ne (le_of_not_gt fun h'=>h (hH.mpr h')) hNz
    obtain ⟨_,⟨z,hz,hz0,hzF⟩⟩:=points (-t/2) (by linarith) (by linarith [ht.1])
    have hzR:z∈ball (0:BVSpace d) R:=ball_subset_ball (by linarith [ht.1]) hz
    have hzT:t<@inner ℝ _ _ e z:=by linarith [(axialCoord_mem e he hz).1]
    have H:=hF ht (axialCoord_mem e he hzR) hzT.le
    rw [←hEqy,←hzF,hz0] at H
    exact hy.resolve_right (by intro h1;rw [h1] at H;norm_num at H)

end
end R136

end

/-! ## R136.PerimeterRescaling -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def perimeterRescale {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) (r:ℝ) (hr:0< r):BVSpace d→ℝ:=
  rescaleDatum (setIndicator E) x r 1 0 hr.ne'

def perimeterRescalePolar {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x:BVSpace d) {r:ℝ} (hr:0< r):
    PolarGradient univ (perimeterRescale E x r hr):=
  rescalePolarGradient (setIndicator_localIntegrable hE) G x hr zero_lt_one 0

lemma perimeterRescale_apply {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) {r:ℝ} (hr:0< r)
    (y:BVSpace d):perimeterRescale E x r hr y=setIndicator E (rescaleHomeo x r hr.ne' y):=by
  simp [perimeterRescale,rescaleDatum]

lemma perimeterRescale_values {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) {r:ℝ} (hr:0< r) (y:BVSpace d):
    perimeterRescale E x r hr y=0∨perimeterRescale E x r hr y=1:=by
  rw [perimeterRescale_apply]
  unfold setIndicator
  by_cases hy:(rescaleHomeo x r hr.ne' y)∈E <;> simp [hy]

lemma perimeterRescale_locallyIntegrable {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r:ℝ} (hr:0< r):LocallyIntegrable (perimeterRescale E x r hr) volume:=
  rescaleDatum_locallyIntegrable (setIndicator_localIntegrable hE) x hr 1 0

lemma integral_indicator_ball {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) (r:ℝ):(∫ y in ball x r,setIndicator E y)=perimeterVolume E x r:=by
  unfold setIndicator perimeterVolume
  rw [integral_indicator hE,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,Measure.restrict_apply hE,mul_one]

lemma perimeterRescale_integral_ball {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (∫ y in ball (0:BVSpace d) s,perimeterRescale E x r hr y)=(r^d)⁻¹*perimeterVolume E x (r*s):=by
  simp_rw [perimeterRescale_apply]
  rw [affine_ball_integral x 0 hr s (setIndicator E),rescaleHomeo_apply,smul_zero,add_zero,integral_indicator_ball hE]

lemma perimeterRescale_complement_integral_ball {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (∫ y in ball (0:BVSpace d) s,1-perimeterRescale E x r hr y)=(r^d)⁻¹*perimeterVolume Eᶜ x (r*s):=by
  simp_rw [perimeterRescale_apply,←setIndicator_complement,←perimeterRescale_apply Eᶜ x hr]
  exact perimeterRescale_integral_ball hE.compl x hr s

lemma perimeterRescale_mass_ball {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (perimeterRescalePolar hE G x hr).mass (ball 0 s)=
      ENNReal.ofReal (r/r^d)*G.mass (ball x (r*s)):=by
  unfold perimeterRescalePolar
  rw [rescalePolarGradient_mass _ _ _ hr zero_lt_one 0 measurableSet_ball,
    rescaleHomeo_ball_image x 0 hr s,rescaleHomeo_apply,smul_zero,add_zero,mul_one]

lemma perimeterRescale_mass_uniform {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x:BVSpace d) {r s:ℝ} (hr:0< r) (hs:0< s)
    (hM:(G.mass (closedBall x (r*s))).toReal≤ perimeterUpperMassC d*(r*s)^(d-1)):
    (perimeterRescalePolar hE G x hr).mass (ball 0 s)≤ ENNReal.ofReal (perimeterUpperMassC d*s^(d-1)):=by
  have hFin:G.mass (closedBall x (r*s))≠⊤:=((measure_mono (subset_univ _)).trans_lt G.finite).ne
  have hN:0≤ perimeterUpperMassC d:= (perimeterUpperMassC_pos hd).le
  rw [perimeterRescale_mass_ball hE G x hr s]
  refine (mul_le_mul_right (measure_mono ball_subset_closedBall) _).trans ?_
  rw [←ENNReal.ofReal_toReal hFin,←ENNReal.ofReal_mul (by positivity:r/r^d≥0)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hM (by positivity:r/r^d≥0)).trans_eq ?_
  have hd0:d≠0:=by omega
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hd0
  rw [hn,Nat.succ_sub_one,mul_pow,pow_succ]
  field_simp [hr.ne'] <;> ring

lemma perimeterRescale_polar_error {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x e:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (∫ y in ball (0:BVSpace d) s,‖(perimeterRescalePolar hE G x hr).polar y-e‖ ∂(perimeterRescalePolar hE G x hr).mass)=
      (r/r^d)*(∫ y in ball x (r*s),‖G.polar y-e‖ ∂G.mass):=by
  let T:=rescaleHomeo x r hr.ne'
  let H:=perimeterRescalePolar hE G x hr
  let F:=fun y:BVSpace d=>‖G.polar y-e‖
  rw [←integral_indicator measurableSet_ball]
  change (∫ y,(ball (0:BVSpace d) s).indicator (fun y=>F (T y)) y ∂
    ((ENNReal.ofReal (r/(r^d*1))) • Measure.map T.symm G.mass))=_
  rw [mul_one,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity:r/r^d≥0)]
  congr 1
  have hMap:=integral_map_equiv (μ:=G.mass) T.symm.toMeasurableEquiv
    ((ball (0:BVSpace d) s).indicator (fun y=>F (T y)))
  change (∫ y,(ball (0:BVSpace d) s).indicator (fun y=>F (T y)) y ∂Measure.map T.symm.toMeasurableEquiv G.mass)=_
  rw [hMap,←integral_indicator measurableSet_ball]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (ball (0:BVSpace d) s).indicator (fun y=>F (T y)) (T.symm y)=(ball x (r*s)).indicator F y
  have hEq:T.symm y∈ball (0:BVSpace d) s↔y∈ball x (r*s):=by
    have Himg:T '' ball (0:BVSpace d) s=ball x (r*s):=by
      unfold T
      rw [rescaleHomeo_ball_image x 0 hr s,rescaleHomeo_apply,smul_zero,add_zero]
    rw [←Himg]
    exact ⟨fun h=>⟨T.symm y,h,T.apply_symm_apply y⟩,fun ⟨z,hz,hEq⟩=>by rwa [←hEq,T.symm_apply_apply]⟩
  by_cases hy:y∈ball x (r*s)
  · rw [indicator_of_mem hy,indicator_of_mem (hEq.mpr hy),T.apply_symm_apply]
  · rw [indicator_of_notMem hy,indicator_of_notMem (fun h=>hy (hEq.mp h))]

theorem actual_polar_ratio_ae {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass,
      Tendsto (fun r:ℝ=>(∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)/
        G.mass (closedBall x r)) (𝓝[>] 0) (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H:=VitaliFamily.ae_tendsto_lintegral_enorm_sub_div_of_integrable
    (Besicovitch.vitaliFamily G.mass) (polarGradient_integrable G)
  filter_upwards [H] with x hx
  simpa only [ofReal_norm,Function.comp_def] using hx.comp (Besicovitch.tendsto_filterAt G.mass x)

end
end R136

end

/-! ## R136.PerimeterTangentCompact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma localL1_integral_inner_tendsto {d:ℕ} {us:ℕ→BVSpace d→ℝ} {u:BVSpace d→ℝ}
    {D A:Set (BVSpace d)} (hAD:A⊆D) (hu:IntegrableOn u D volume)
    (hus:∀ j,IntegrableOn (us j) D volume)
    (hT:Tendsto (fun j=>∫ y in D,‖us j y-u y‖) atTop (𝓝 0)):
    Tendsto (fun j=>∫ y in A,us j y) atTop (𝓝 (∫ y in A,u y)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero_norm _ hT
  intro j
  rw [norm_norm,←integral_sub ((hus j).mono_set hAD) (hu.mono_set hAD)]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_mono_set ((hus j).sub hu).norm (Eventually.of_forall fun _=>norm_nonneg _)
    (Eventually.of_forall hAD)

lemma perimeterRescale_uniform_phase {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r s:ℝ} (hr:0< r) (hs:0< s)
    (hV:perimeterLowerPhaseC d*(r*s)^d≤ perimeterVolume E x (r*s)):
    perimeterLowerPhaseC d*s^d≤∫ y in ball (0:BVSpace d) s,perimeterRescale E x r hr y:=by
  rw [perimeterRescale_integral_ball hE x hr s]
  have H:=mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr (pow_nonneg hr.le d))
  rw [mul_pow] at H
  have hEq:(r^d)⁻¹*(perimeterLowerPhaseC d*(r^d*s^d))=perimeterLowerPhaseC d*s^d:=by
    field_simp [hr.ne'] <;> ring
  rwa [hEq] at H

lemma perimeterRescale_error_tends {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x e:BVSpace d)
    {r:ℕ→ℝ} (hr:∀ j,0< r j) (hrt:Tendsto r atTop (𝓝 0))
    {s:ℝ} (hs:0< s) (hMass:∀ t : ℝ, 0< t → 0< G.mass (closedBall x t))
    (hUpper:∀ j,(G.mass (closedBall x (r j*s))).toReal≤ perimeterUpperMassC d*(r j*s)^(d-1))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/
          G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun j=>∫ y in ball (0:BVSpace d) s,‖(perimeterRescalePolar hE G x (hr j)).polar y-e‖
      ∂(perimeterRescalePolar hE G x (hr j)).mass) atTop (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hT:Tendsto (fun j=>r j*s) atTop (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j=>mul_pos (hr j) hs⟩
    simpa using hrt.mul_const s
  let Q:=fun j=>((∫⁻ y in closedBall x (r j*s),ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/
      G.mass (closedBall x (r j*s))).toReal
  have hQ:Tendsto Q atTop (𝓝 0):=by
    simpa only [ENNReal.toReal_zero,Function.comp_def,Q] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hRatio.comp hT)
  let C:=perimeterUpperMassC d*s^(d-1)
  have hC:0≤ C:=mul_nonneg (perimeterUpperMassC_pos hd).le (pow_nonneg hs.le _)
  have hQT:Tendsto (fun j=>C*Q j) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=C)).mul hQ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQT
    (fun j=>integral_nonneg fun _=>norm_nonneg _)
  intro j
  let v:=r j
  let M:=G.mass (closedBall x (v*s))
  have hM0:0< M:=hMass _ (mul_pos (hr j) hs)
  have hMF:M≠⊤:=measure_ne_top _ _
  have hMR:0< M.toReal:=ENNReal.toReal_pos hM0.ne' hMF
  have hI:Integrable (fun y=>‖G.polar y-e‖) (G.mass.restrict (closedBall x (v*s))):=
    ((polarGradient_integrable G).sub (integrable_const _)).norm.integrableOn
  have hQeq:Q j=(∫ y in closedBall x (v*s),‖G.polar y-e‖ ∂G.mass)/M.toReal:=by
    unfold Q v M
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _),ENNReal.toReal_div,
      ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  have hv:0< v:=hr j
  have hVV:0≤ v/v^d:=div_nonneg hv.le (pow_nonneg hv.le _)
  have hMbound:v/v^d*M.toReal≤ C:=by
    have hUpper':M.toReal≤ perimeterUpperMassC d*(v*s)^(d-1):=hUpper j
    refine (mul_le_mul_of_nonneg_left hUpper' hVV).trans_eq ?_
    unfold C
    obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    rw [hn,Nat.succ_sub_one,mul_pow,pow_succ]
    field_simp [hv.ne'] <;> ring
  have hInt:∫ y in closedBall x (v*s),‖G.polar y-e‖ ∂G.mass=M.toReal*Q j:=by
    rw [hQeq]
    field_simp [hMR.ne']
  change (∫ y in ball (0:BVSpace d) s,‖(perimeterRescalePolar hE G x (hr j)).polar y-e‖ ∂(perimeterRescalePolar hE G x (hr j)).mass)≤ C*Q j
  rw [perimeterRescale_polar_error]
  calc
    _≤ v/v^d*(∫ y in closedBall x (v*s),‖G.polar y-e‖ ∂G.mass):=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hI (Eventually.of_forall fun _=>norm_nonneg _) (Eventually.of_forall ball_subset_closedBall)) hVV
    _=(v/v^d*M.toReal)*Q j:=by rw [hInt,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_right hMbound ENNReal.toReal_nonneg

/-- Any actual sequence of shrinking radii at a reduced-orientation
finite-perimeter point has a subsequence whose centered rescalings converge
in L1 on the unit ball to the centered halfspace with the actual polar normal.
All density and compactness inputs come from actual proofs above. -/
theorem perimeter_tangent_subsequence {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x e:BVSpace d) (he:‖e‖=1) {ρ:ℝ} (hρ:0<ρ)
    (hMass:∀ t : ℝ, 0< t → 0< G.mass (closedBall x t))
    (hOri:∀ t : ℝ, 0< t → t<ρ →(∫ y in closedBall x t,‖G.polar y-e‖ ∂G.mass)≤(G.mass (closedBall x t)).toReal/4)
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0< r j) (hrsmall:∀ j,3*r j<ρ)
    (hrt:Tendsto r atTop (𝓝 0)):
    ∃ ι:ℕ→ℕ,StrictMono ι ∧
      Tendsto (fun j=>∫ y in ball (0:BVSpace d) 1,‖perimeterRescale E x (r (ι j)) (hr (ι j)) y-setIndicator (highHalf 0 e) y‖)
        atTop (𝓝 0):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  let V:=fun j=>perimeterRescale E x (r j) (hr j)
  let P:=fun j=>perimeterRescalePolar hE G x (hr j)
  have hVL:∀ j,LocallyIntegrable (V j) volume:=fun j=>perimeterRescale_locallyIntegrable hE x (hr j)
  have h01:=fun j y=>perimeterRescale_values E x (hr j) y
  have hDens (t:ℝ) (ht:0< t) (htR:t<ρ):=
    perimeter_density_of_reduced_orientation hd hE G x e he hρ hMass hOri t ht htR
  let N:=perimeterUpperMassC d*3^(d-1)
  have hN:0≤ N:=mul_nonneg (perimeterUpperMassC_pos hd).le (by positivity)
  have hVar (j:ℕ):(P j).mass (ball 0 3)≤ ENNReal.ofReal N:=
    perimeterRescale_mass_uniform hd hE G x (hr j) (by norm_num) (hDens (r j*3) (mul_pos (hr j) (by norm_num)) (by linarith [hrsmall j])).2.2
  let B:=ball (0:BVSpace d) 2
  let M:ℝ:=(volume (ball (0:BVSpace d) 3)).toReal
  have hL1 (j:ℕ):(∫ y in ball (0:BVSpace d) 3,‖V j y‖)≤ M:=by
    haveI:IsFiniteMeasure (volume.restrict (ball (0:BVSpace d) 3)):=⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
    refine (integral_mono ((localIntegrable_ball (hVL j) 0 3).norm) (integrable_const (1:ℝ))
      (fun y=>by change ‖V j y‖≤(1:ℝ);have hh:V j y=0∨V j y=1:=h01 j y;rcases hh with h|h <;> simp [h])).trans_eq ?_
    rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
  obtain ⟨u,ι,hι,hu,hConv⟩:=bv_local_compactness V hVL P 0 (r:=2) (s:=3) (R:=3)
    (by norm_num) le_rfl ENNReal.toReal_nonneg hN hL1 hVar
  let w:=B.indicator u
  have hw:Integrable w volume:=hu.integrable_indicator measurableSet_ball
  have hwI:IntegrableOn w B volume:=hw.integrableOn
  have hWB:∀ᵐ y ∂volume.restrict B,w y=u y:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=2))] with y hy
    exact indicator_of_mem hy u
  have hConvW:Tendsto (fun j=>∫ y in B,‖V (ι j) y-w y‖) atTop (𝓝 0):=by
    apply hConv.congr
    intro j
    apply integral_congr_ae
    filter_upwards [hWB] with y hy
    rw [hy]
  have hErr:=perimeterRescale_error_tends hd hE G x e hr hrt (s:=2) (by norm_num) hMass
    (fun j=>(hDens (r j*2) (mul_pos (hr j) (by norm_num)) (by linarith [hrsmall j,hr j])).2.2) hRatio
  have hAx:=axialDistribution_of_L1_polar_limit (fun j=>P (ι j)) (fun j=>hVL (ι j)) measurableSet_ball
    hwI (fun j=>localIntegrable_ball (hVL (ι j)) 0 2) hConvW e he (hErr.comp hι.tendsto_atTop)
  have hw01:=actual_indicator_L1_limit measurableSet_ball measure_ball_lt_top hwI
    (fun j=>localIntegrable_ball (hVL (ι j)) 0 2) (fun j=>h01 (ι j)) hConvW
  have hPos (s:ℝ) (hs:0< s) (hsR:s<2):0<∫ y in ball (0:BVSpace d) s,w y:=by
    have hT:=localL1_integral_inner_tendsto (ball_subset_ball hsR.le) hwI
      (fun j=>localIntegrable_ball (hVL (ι j)) 0 2) hConvW
    have hLow:=ge_of_tendsto' hT (fun j=>perimeterRescale_uniform_phase hd hE x (hr (ι j)) hs
      (hDens (r (ι j)*s) (mul_pos (hr (ι j)) hs) (by nlinarith [hrsmall (ι j),hr (ι j),hsR])).1)
    exact (mul_pos (perimeterLowerPhaseC_pos hd) (pow_pos hs _)).trans_le hLow
  have hNeg (s:ℝ) (hs:0< s) (hsR:s<2):0<∫ y in ball (0:BVSpace d) s,(1-w y):=by
    have hT:Tendsto (fun j=>∫ y in B,‖(1-V (ι j) y)-(1-w y)‖) atTop (𝓝 0):=by
      apply hConvW.congr
      intro j
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change ‖V (ι j) y-w y‖=‖(1-V (ι j) y)-(1-w y)‖
      rw [show (1-V (ι j) y)-(1-w y)= -(V (ι j) y-w y) by ring,norm_neg]
    have hV':∀ j,IntegrableOn (fun y=>1-V (ι j) y) B volume:=fun j=>
      (integrableOn_const (C:=(1:ℝ)) (hs:=measure_ball_lt_top.ne)).sub (localIntegrable_ball (hVL (ι j)) 0 2)
    have hw':IntegrableOn (fun y=>1-w y) B volume:=(integrableOn_const (C:=(1:ℝ)) (hs:=measure_ball_lt_top.ne)).sub hwI
    have H:=localL1_integral_inner_tendsto (ball_subset_ball hsR.le) hw' hV' hT
    have hB (j:ℕ):perimeterLowerPhaseC d*s^d≤∫ y in ball (0:BVSpace d) s,(1-V (ι j) y):=by
      simp_rw [show (fun y=>1-V (ι j) y)=perimeterRescale Eᶜ x (r (ι j)) (hr (ι j)) from funext (fun y=>by
        unfold V
        rw [perimeterRescale_apply,perimeterRescale_apply,setIndicator_complement])]
      exact perimeterRescale_uniform_phase hd hE.compl x (hr (ι j)) hs
        (hDens (r (ι j)*s) (mul_pos (hr (ι j)) hs) (by nlinarith [hrsmall (ι j),hr (ι j),hsR])).2.1
    exact (mul_pos (perimeterLowerPhaseC_pos hd) (pow_pos hs _)).trans_le (ge_of_tendsto' H hB)
  have hAE:=axial_indicator_centered_halfspace hw.locallyIntegrable (by norm_num:0<(2:ℝ)) e he hAx hw01 hPos hNeg
  refine ⟨ι,hι,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hConvW (fun j=>integral_nonneg fun _=>norm_nonneg _) 
  intro j
  have hEq:(∫ y in B,‖V (ι j) y-setIndicator (highHalf 0 e) y‖)=∫ y in B,‖V (ι j) y-w y‖:=by
    apply integral_congr_ae
    filter_upwards [hAE] with y hy
    rw [hy]
  change (∫ y in ball (0:BVSpace d) 1,‖V (ι j) y-setIndicator (highHalf 0 e) y‖)≤∫ y in B,‖V (ι j) y-w y‖
  rw [←hEq]
  exact setIntegral_mono_set ((localIntegrable_ball (hVL (ι j)) 0 2).sub
      (localIntegrable_ball (setIndicator_localIntegrable (measurableSet_highHalf 0 e)) 0 2)).norm
    (Eventually.of_forall fun _=>norm_nonneg _) (Eventually.of_forall (ball_subset_ball (by norm_num)))

end
end R136

end

/-! ## R136.PerimeterTangentFull -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma perimeter_step_error_rescale {d:ℕ} (E:Set (BVSpace d)) (x e y:BVSpace d)
    {r:ℝ} (hr:0< r):
    stepError (setIndicator E) 0 1 x e (rescaleHomeo x r hr.ne' y)=
      ENNReal.ofReal ‖perimeterRescale E x r hr y-setIndicator (highHalf 0 e) y‖:=by
  have hH:rescaleHomeo x r hr.ne' y∈highHalf x e↔y∈highHalf (0:BVSpace d) e:=by
    unfold highHalf
    simp only [mem_setOf_eq,rescaleHomeo_apply,add_sub_cancel_left,_root_.sub_zero,real_inner_smul_left]
    exact mul_pos_iff_of_pos_left hr
  rw [stepError,perimeterRescale_apply,Real.norm_eq_abs]
  unfold setIndicator
  by_cases hy:y∈highHalf (0:BVSpace d) e
  · rw [if_pos (hH.mpr hy),indicator_of_mem hy]
  · rw [if_neg (fun h=>hy (hH.mp h)),indicator_of_notMem hy]

lemma perimeter_step_error_avg {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x e:BVSpace d) {r:ℝ} (hr:0< r):
    posBallAvg (stepError (setIndicator E) 0 1 x e) x r=
      ENNReal.ofReal (∫ y in ball (0:BVSpace d) 1,‖perimeterRescale E x r hr y-setIndicator (highHalf 0 e) y‖)/unitVolume d:=by
  have H:=affine_posBallAvg x (0:BVSpace d) hr (by norm_num:0<(1:ℝ))
    (stepError (setIndicator E) 0 1 x e)
  rw [rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H
  rw [←H]
  unfold posBallAvg unitVolume
  congr 1
  simp_rw [perimeter_step_error_rescale E x e _ hr]
  symm
  exact ofReal_integral_eq_lintegral_ofReal ((localIntegrable_ball (perimeterRescale_locallyIntegrable hE x hr) 0 1).sub
    (localIntegrable_ball (setIndicator_localIntegrable (measurableSet_highHalf 0 e)) 0 1)).norm
    (Eventually.of_forall fun _=>norm_nonneg _)

/-- The actual reduced-orientation finite perimeter point has a genuine
strong L1 half-space tangent at ALL radii, not only a chosen subsequence. -/
theorem perimeter_tangent_full {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x e:BVSpace d) (he:‖e‖=1) {ρ:ℝ} (hρ:0<ρ)
    (hMass:∀ t : ℝ, 0< t → 0< G.mass (closedBall x t))
    (hOri:∀ t : ℝ, 0< t → t<ρ →(∫ y in closedBall x t,‖G.polar y-e‖ ∂G.mass)≤(G.mass (closedBall x t)).toReal/4)
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>posBallAvg (stepError (setIndicator E) 0 1 x e) x r) (𝓝[>] 0) (𝓝 0):=by
  let F:=fun r:ℝ=>posBallAvg (stepError (setIndicator E) 0 1 x e) x r
  by_contra H
  rw [tendsto_order] at H
  push_neg at H
  obtain ⟨ε,hε,hN⟩:=H (fun b hb=>Eventually.of_forall fun r=>hb.trans_le (zero_le))
  have hN':∀ s:ℝ,0< s→∃r:ℝ,0< r ∧ r< s ∧ ε≤ F r:=by
    intro s hs
    have hS: Ioo 0 s ∈ 𝓝[>] (0:ℝ):=inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs))
    by_contra! hn
    exact hN (Filter.mem_of_superset hS (fun r hr=>by
      change ¬ ε ≤ F r
      exact not_le_of_gt (hn r hr.1 hr.2)))
  choose r hPos hSmall hBad using fun j:ℕ=>hN' (min (ρ/4) (1/((j:ℝ)+1))) (lt_min (by positivity) (by positivity))
  have hR:Tendsto r atTop (𝓝 0):=squeeze_zero (fun j=>(hPos j).le)
    (fun j=>(hSmall j).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ι,hι,hC⟩:=perimeter_tangent_subsequence hd hE G x e he hρ hMass hOri hRatio r hPos
    (fun j=>by linarith [(hSmall j).trans_le (min_le_left _ _)]) hR
  have hT:Tendsto (fun j=>F (r (ι j))) atTop (𝓝 0):=by
    have H: Tendsto (fun j=>ENNReal.ofReal (∫ y in ball (0:BVSpace d) 1,
      ‖perimeterRescale E x (r (ι j)) (hPos (ι j)) y-setIndicator (highHalf 0 e) y‖)/unitVolume d) atTop (𝓝 0):=by
      have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hC
      have H:=ENNReal.Tendsto.div_const h (Or.inr (unitVolume_pos d).ne')
      simpa using H
    exact H.congr fun j=>(perimeter_step_error_avg hE x e (hPos (ι j))).symm
  exact (not_le_of_gt hε) (ge_of_tendsto' hT (fun j=>hBad (ι j)))

theorem perimeter_step_ae {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E)):
    ∀ᵐ x ∂G.mass,‖G.polar x‖=1 ∧ Tendsto (fun r:ℝ=>
      posBallAvg (stepError (setIndicator E) 0 1 x (G.polar x)) x r) (𝓝[>] 0) (𝓝 0):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  filter_upwards [polar_reduced_orientation_ae G,actual_polar_ratio_ae G] with x hx hR
  obtain ⟨he,hMass,ρ,hρ,hOri⟩:=hx
  exact ⟨he,perimeter_tangent_full hd hE G x (G.polar x) he hρ hMass hOri hR⟩

end
end R136

end

/-! ## R136.PerimeterTraceHausdorff -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
theorem actualPerimeter_indicator_density_cover {n:ℕ} {E:Set (BVSpace (n+1))} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):
    ∃ c:ℕ→ℝ≥0∞,(∀ k,0< c k ∧ c k≠⊤) ∧
      ∀ x∉⋃k,codimUpperDensitySet G.mass (c k) n,
        strongApproxValue (setIndicator E) x 0 ∨ strongApproxValue (setIndicator E) x 1:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  let a(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let c(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (a k*V/((2:ℝ)^(n+1)*2^n))
  let A(k:ℕ):Set (BVSpace (n+1)):=codimUpperDensitySet G.mass (c k) n
  have hk(k:ℕ):0< c k:=ENNReal.ofReal_pos.mpr (by unfold a;positivity)
  refine ⟨c,fun k=>⟨hk k,ENNReal.ofReal_ne_top⟩,?_⟩
  change ∀ x∉⋃k,A k,_
  intro x hx
  let p:=realBallMean (setIndicator E) x
  have hVar:Tendsto (fun r=>p r*(1-p r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hb.trans_le (mul_nonneg (setIndicator_mean_bounds hE x hr).1 (sub_nonneg.mpr (setIndicator_mean_bounds hE x hr).2))
    · intro b hb
      obtain ⟨k,hk'⟩:=exists_nat_one_div_lt hb
      have hk'' : a k < b:=hk'
      have hxk:x∉A k:=fun h=>hx (mem_iUnion.mpr ⟨k,h⟩)
      change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0< r ∧ r≤ε ∧ c k*(ENNReal.ofReal r)^n≤ G.mass (ball x r)) at hxk
      push_neg at hxk
      obtain ⟨ε,hε,hNo⟩:=hxk
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
      have hmid:p r*(1-p r)< a k:=by
        by_contra hn
        have hn':a k≤ p r*(1-p r):=le_of_not_gt hn
        have H:=setIndicator_density_midpoint hE G x hr (show 0< a k by unfold a;positivity) hn'
        exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0< r from hr)) (by linarith [show r<ε/2 from hrε]))) H
      exact hmid.trans hk''
  apply setIndicator_strong_of_endpoint hE x
  exact continuous_density_endpoint (realBallMean_radius_continuousOn (setIndicator_localIntegrable hE) x)
    (fun r hr=>setIndicator_mean_bounds hE x hr) hVar

/-- Actual finite-perimeter trichotomy at codimension-one Hausdorff-almost
every point. No abstract existence of geometric traces is assumed. -/
theorem actual_perimeter_traces_hausdorff_ae {n:ℕ} (hn:1≤ n)
    {E:Set (BVSpace (n+1))} (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E)):
    ∀ᵐ x ∂μH[(n:ℝ)],strongApproxValue (setIndicator E) x 0∨
      strongApproxValue (setIndicator E) x 1∨
      ∃ e:BVSpace (n+1),‖e‖=1 ∧ Tendsto (fun r:ℝ=>
        posBallAvg (stepError (setIndicator E) 0 1 x e) x r) (𝓝[>] 0) (𝓝 0):=by
  let I:=fun x:BVSpace (n+1)=>‖G.polar x‖=1 ∧ Tendsto (fun r:ℝ=>
        posBallAvg (stepError (setIndicator E) 0 1 x (G.polar x)) x r) (𝓝[>] 0) (𝓝 0)
  let S:= {x|¬I x}
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hS:G.mass S=0:=ae_iff.mp (perimeter_step_ae (by omega) hE G)
  obtain ⟨c,hc,hNo⟩:=actualPerimeter_indicator_density_cover hE G
  let A:=fun k=>S∩codimUpperDensitySet G.mass (c k) n
  have hN(k:ℕ):μH[(n:ℝ)] (A k)=0:=hausdorff_null_of_measure_null_on_density G.mass
      (hc k).1 (hc k).2 n inter_subset_right
      (measure_mono_null inter_subset_left hS)
  have hAE:∀ᵐ x ∂μH[(n:ℝ)],x∉⋃ k,A k:=by
    rw [ae_iff];simpa only [not_not,setOf_mem_eq] using measure_iUnion_null hN
  filter_upwards [hAE] with x hx
  by_cases h:I x
  · exact Or.inr (Or.inr ⟨G.polar x,h⟩)
  · have hA:x∉⋃k,codimUpperDensitySet G.mass (c k) n:=by
      intro hh
      obtain ⟨k,hk⟩:=mem_iUnion.mp hh
      exact hx (mem_iUnion.mpr ⟨k,h,hk⟩)
    rcases hNo x hA with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end
end R136

end

/-! ## R136.BVUpperFiniteDensity -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Every actual finite measure has finite upper (d-1)-density at
codimension-one Hausdorff-almost every point. -/
theorem hausdorff_ae_finite_upper_density {d:ℕ} (μ:Measure (X d)) [IsFiniteMeasure μ] (n:ℕ):
    ∀ᵐ x ∂μH[(n:ℝ)],∃ C:ℝ,0< C ∧ ∃ ρ:ℝ,0<ρ ∧ ∀ r:ℝ,0 < r → r < ρ →
       μ (ball x r)≤ ENNReal.ofReal C*(ENNReal.ofReal r)^n:=by
  let c:=fun k:ℕ=>(k:ℝ≥0∞)+1
  let S:=⋂ k,codimUpperDensitySet μ (c k) n
  have hC(k:ℕ):0< c k:=by unfold c; positivity
  have hCt(k:ℕ):c k≠⊤:=by simp [c]
  have hB(k:ℕ):μH[(n:ℝ)] S≤(6:ℝ≥0∞)^n*μ univ/c k:=
    (measure_mono (iInter_subset _ k)).trans (codimUpperDensitySet_hausdorff_le μ (hC k) (hCt k) n)
  have hT:Tendsto (fun k=>((6:ℝ≥0∞)^n*μ univ)/c k) atTop (𝓝 0):=by
    have hInv:Tendsto (fun k=>1/c k) atTop (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h:=fun k:ℕ=>(k:ℝ≥0∞)⁻¹) ENNReal.tendsto_inv_nat_nhds_zero
        (fun _=>zero_le) (fun k=>by rw [one_div];exact ENNReal.inv_le_inv.mpr (le_self_add))
    have H:=((ENNReal.continuous_const_mul (a:=(6:ℝ≥0∞)^n*μ univ)
      (ENNReal.mul_ne_top (by simp) (measure_ne_top μ _))).continuousAt.tendsto.comp hInv)
    simpa only [div_eq_mul_inv,one_div,Function.comp_def,mul_zero,one_mul] using H
  have hNull:μH[(n:ℝ)] S=0:=le_antisymm (ge_of_tendsto' hT hB) (zero_le)
  have hAE:∀ᵐ x ∂μH[(n:ℝ)],x∉S:=by rw [ae_iff];simpa only [not_not,setOf_mem_eq] using hNull
  filter_upwards [hAE] with x hx
  unfold S at hx
  rw [mem_iInter] at hx
  push_neg at hx
  obtain ⟨k,hk⟩:=hx
  unfold codimUpperDensitySet at hk
  simp only [mem_setOf_eq] at hk
  push_neg at hk
  obtain ⟨ρ,hρ,hB⟩:=hk
  exact ⟨(k:ℝ)+1,by positivity,ρ,hρ,fun r hr hrρ=>by
    have H:μ (ball x r)< c k*(ENNReal.ofReal r)^n:=hB r hr hrρ.le
    simpa [c,ENNReal.ofReal_add (Nat.cast_nonneg k) (by norm_num:0≤(1:ℝ))] using H.le⟩

end
end R136

end

/-! ## R136.BVDenseLevelTraces -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- A genuine finite-perimeter dense family of thresholds, all of whose
actual traces are jointly defined Hausdorff-almost everywhere. -/
theorem actualBV_dense_level_traces_ae {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∃ t:RationalInterval→ℝ,
      (∀ a b:ℝ,a< b→∃ i:RationalInterval,a< t i ∧ t i< b) ∧
      ∀ᵐ x ∂μH[(n:ℝ)],∀ i:RationalInterval,
        strongApproxValue (superlevelIndicator u (t i)) x 0 ∨
        strongApproxValue (superlevelIndicator u (t i)) x 1 ∨
        ∃ e:BVSpace (n+1),‖e‖=1 ∧ Tendsto (fun r:ℝ=>
          posBallAvg (stepError (superlevelIndicator u (t i)) 0 1 x e) x r) (𝓝[>] 0) (𝓝 0):=by
  have H(i:RationalInterval):∃ t:ℝ,(i.1.1:ℝ)< t ∧ t<(i.1.2:ℝ) ∧
      Nonempty (PolarGradient univ (superlevelIndicator u t)):=
    actualBV_goodLevel_in_interval hu G (by exact_mod_cast i.2)
  choose t ht1 ht2 hG using H
  refine ⟨t,?_,?_⟩
  · intro a b hab
    obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn hab
    obtain ⟨r,hr1,hr2⟩:=exists_rat_btwn hq2
    let i:RationalInterval:=⟨(q,r),by exact_mod_cast hr1⟩
    exact ⟨i,hq1.trans (ht1 i),(ht2 i).trans hr2⟩
  apply ae_all_iff.mpr
  intro i
  let E:Set (BVSpace (n+1)):={x|t i< u x}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have he:superlevelIndicator u (t i)=setIndicator E:=by
    funext x
    unfold superlevelIndicator setIndicator E
    by_cases hx:t i< u x <;> simp [hx]
  obtain ⟨Gi⟩:=hG i
  rw [he] at Gi ⊢
  exact actual_perimeter_traces_hausdorff_ae hn hE Gi

end
end R136

end

/-! ## R136.StepSubball -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma capRate_lt_one {d:ℕ} {α:ℝ} (hα:0<α) (h1:α<1)
    {e:BVSpace d} (he:‖e‖=1):capRate α e<1:=by
  have ht:capRate α e≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (capRate_le_one α e)
  have H:=capFraction_lt_one_of_lt_one hα h1 he
  have heq:(capRate α e).toReal=capFraction α e:=by
    unfold capRate capFraction
    rw [ENNReal.toReal_div]
    rfl
  exact (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mp (by rw [heq,ENNReal.toReal_one];exact H)

lemma high_subball {d:ℕ} (x e:BVSpace d) (he:‖e‖=1) {r:ℝ} (hr:0< r):
    ball (x+(r/2)•e) (r/4)⊆ball x r∩highHalf x e:=by
  intro y hy
  let c:=x+(r/2)•e
  have hDist:dist c x=r/2:=by
    unfold c
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity:r/2≥0),he,mul_one]
  refine ⟨?_,?_⟩
  · change dist y x< r
    have H:=dist_triangle y c x
    change dist y c< r/4 at hy
    linarith
  · have H:=abs_real_inner_le_norm (y-c) e
    rw [he,mul_one] at H
    have hEq:@inner ℝ _ _ (y-x) e=@inner ℝ _ _ (y-c) e+r/2:=by
      rw [show y-x=(y-c)+(r/2)•e by unfold c;abel,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
      ring
    have hy':‖y-c‖< r/4:=by simpa [dist_eq_norm,c] using hy
    change 0<@inner ℝ _ _ (y-x) e
    rw [hEq]
    linarith [neg_abs_le (@inner ℝ _ _ (y-c) e)]

lemma low_subball {d:ℕ} (x e:BVSpace d) (he:‖e‖=1) {r:ℝ} (hr:0< r):
    ball (x-(r/2)•e) (r/4)⊆ball x r∩(highHalf x e)ᶜ:=by
  have H:=high_subball x (-e) (by simpa using he) hr
  rw [show x+(r/2)•(-e)=x-(r/2)•e by rw [smul_neg,sub_eq_add_neg]] at H
  intro y hy
  refine ⟨(H hy).1,?_⟩
  have hh:(0:ℝ)<@inner ℝ _ _ (y-x) (-e):=(H hy).2
  rw [inner_neg_right] at hh
  change ¬0<@inner ℝ _ _ (y-x) e
  linarith

lemma subball_volume_ratio {d:ℕ} [Nonempty (Fin d)] (x y:BVSpace d) {r:ℝ} (hr:0< r):
    volume (ball y (r/4))/volume (ball x r)=ENNReal.ofReal ((1/4:ℝ)^d):=by
  rw [volume_ball_scale y (by positivity),volume_ball_scale x hr,
    mul_comm (ENNReal.ofReal ((r/4)^d)),mul_comm (ENNReal.ofReal (r^d)),
    ENNReal.mul_div_mul_left _ _ (unitVolume_pos d).ne' (unitVolume_ne_top d),
    ←ENNReal.ofReal_div_of_pos (pow_pos hr _),←div_pow]
  congr 2
  field_simp [hr.ne'] <;> ring

end
end R136

end
