module

public import R411.ScalarCZDecomposition
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! ## R411.ScalarCZCutCount -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

/-- A fixed real point can belong to at most two closures of half-open
intervals with disjoint interiors and positive lengths. -/
lemma czClosedMultiplicity (S : Finset CZInterval) (hpos : ∀ i∈S,i.1 < i.2)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) (t : ℝ) :
    (S.filter fun i=>t∈Icc i.1 i.2).card≤2 := by
  let T := S.filter fun i=>t∈Icc i.1 i.2
  let f (i : T) : Bool := decide (i.val.1<t)
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hi := Finset.mem_filter.mp i.property
    have hj := Finset.mem_filter.mp j.property
    have hsame : i.val.1<t ↔ j.val.1<t := by
      constructor <;> intro h
      · have H : f i=true := by simp [f,h]
        have H' : f j=true := hij.symm.trans H
        simpa [f] using! H'
      · have H : f j=true := by simp [f,h]
        have H' : f i=true := hij.trans H
        simpa [f] using! H'
    have hd' := Set.disjoint_left.mp (hd i.val hi.1 j.val hj.1 hne)
    by_cases h : i.val.1<t
    · have hj' := hsame.mp h
      let x := (max i.val.1 j.val.1+t)/2
      have hh : max i.val.1 j.val.1<t := max_lt h hj'
      have hx1 : max i.val.1 j.val.1≤x := by dsimp [x]; linarith
      have hx2 : x<t := by dsimp [x]; linarith
      exact hd' ⟨(le_max_left _ _).trans hx1,hx2.trans_le hi.2.2⟩
        ⟨(le_max_right _ _).trans hx1,hx2.trans_le hj.2.2⟩
    · have hj' : ¬j.val.1<t := fun h'=>h (hsame.mpr h')
      have he : i.val.1=t := le_antisymm hi.2.1 (le_of_not_gt h)
      have he' : j.val.1=t := le_antisymm hj.2.1 (le_of_not_gt hj')
      exact hd' ⟨hi.2.1,by rw [← he]; exact hpos _ hi.1⟩ ⟨hj.2.1,by rw [← he']; exact hpos _ hj.1⟩
  simpa using! Fintype.card_le_of_injective f hf

lemma czNear_boundaries (i : CZInterval) (x r : ℝ)
    (h : abs (r-abs (x-czCenter i))≤czHalf i) :
    x-r∈Icc i.1 i.2 ∨ x+r∈Icc i.1 i.2 := by
  unfold czHalf czCenter at h
  rcases le_or_gt 0 (x-(i.1+i.2)/2) with hp|hn
  · rw [abs_of_nonneg hp,abs_le] at h
    left
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · rw [abs_of_neg hn,abs_le] at h
    right
    exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma czNearMultiplicity (S : Finset CZInterval) (hpos : ∀ i∈S,i.1 < i.2)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) (x r : ℝ) :
    (S.filter fun i=>abs (r-abs (x-czCenter i))≤czHalf i).card≤4 := by
  let A := S.filter fun i=>x-r∈Icc i.1 i.2
  let B := S.filter fun i=>x+r∈Icc i.1 i.2
  have H : (S.filter fun i=>abs (r-abs (x-czCenter i))≤czHalf i)⊆A∪B := by
    intro i hi
    obtain ⟨hi,hnear⟩ := Finset.mem_filter.mp hi
    rcases czNear_boundaries i x r hnear with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hA : A.card≤2 := czClosedMultiplicity S hpos hd (x-r)
  have hB : B.card≤2 := czClosedMultiplicity S hpos hd (x+r)
  exact (Finset.card_le_card H).trans ((Finset.card_union_le _ _).trans (by omega))

end
end R411

end

/-! ## R411.ScalarCZTailBudget -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

lemma czPositiveTailUnit (r : ℝ) (hr : 0<r) :
    (∫⁻ t in Ioi r,ENNReal.ofReal (r/(abs t)^2))=1 := by
  have H (t : ℝ) (ht : t∈Ioi r) : r/(abs t)^2=r*t^(-2:ℝ) := by
    have ht' : 0<t := hr.trans ht
    rw [abs_of_pos ht',Real.rpow_neg ht'.le,Real.rpow_two,div_eq_mul_inv]
  have hI : IntegrableOn (fun t : ℝ=>r*t^(-2:ℝ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr).const_mul r
  rw [lintegral_congr_ae (show (fun t=>ENNReal.ofReal (r/(abs t)^2))=ᵐ[volume.restrict (Ioi r)] (fun t=>ENNReal.ofReal (r*t^(-2:ℝ))) from by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht; rw [H t ht])]
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht; exact mul_nonneg hr.le (Real.rpow_nonneg (hr.le.trans ht.le) _)),integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr]
  norm_num [Real.rpow_neg_one]
  field_simp [hr.ne']

def czTailWeight (i : CZInterval) (x : ℝ) : ℝ≥0∞ :=
  ({x : ℝ|2*czHalf i<abs (x-czCenter i)}).indicator
    (fun x=>ENNReal.ofReal ((2*czHalf i)/(abs (x-czCenter i))^2)) x

lemma czTailWeight_measurable (i : CZInterval) : Measurable (czTailWeight i) := by
  unfold czTailWeight
  exact (by fun_prop : Measurable (fun x : ℝ=>ENNReal.ofReal ((2*czHalf i)/(abs (x-czCenter i))^2))).indicator
    (measurableSet_lt measurable_const (by fun_prop))

lemma czTailWeight_mass (i : CZInterval) (hi : 0<czHalf i) :
    (∫⁻ x,czTailWeight i x)=2 := by
  let r := 2*czHalf i
  have hr : 0<r := by dsimp [r]; positivity
  let F : ℝ→ℝ≥0∞ := (symmetricTail r).indicator (fun t=>ENNReal.ofReal (r/(abs t)^2))
  have HE : czTailWeight i = fun x=>F (x-czCenter i) := by
    funext x
    unfold czTailWeight F symmetricTail r
    rfl
  rw [HE,lintegral_sub_right_eq_self]
  unfold F
  rw [lintegral_indicator (measurable_symmetricTail r)]
  have hE : symmetricTail r=Ioi r ∪ Iio (-r) := by
    ext x
    simp only [symmetricTail,mem_setOf_eq,lt_abs,mem_union,mem_Ioi,mem_Iio]
    constructor <;> rintro (h|h)
    · exact Or.inl h
    · right; linarith
    · exact Or.inl h
    · right; linarith
  rw [hE,lintegral_union measurableSet_Iio (by rw [Set.disjoint_left]; intro x hx hy; linarith [show r<x from hx,show x< -r from hy])]
  have hneg : (∫⁻ t in Iio (-r),ENNReal.ofReal (r/(abs t)^2))=∫⁻ t in Ioi r,ENNReal.ofReal (r/(abs t)^2) := by
    have HE : (Neg.neg : ℝ→ℝ) ⁻¹' Iio (-r)=Ioi r := by ext t; simp
    have HM := (Measure.measurePreserving_neg (volume:Measure ℝ)).restrict_preimage (measurableSet_Iio (a:=-r))
    rw [HE] at HM
    rw [← HM.lintegral_comp_emb measurableEmbedding_neg]
    simp [abs_neg]
  rw [hneg,czPositiveTailUnit r hr]
  norm_num

def czBadBudget (f : ℝ→ℂ) (S : Finset CZInterval) (x : ℝ) : ℝ≥0∞ :=
  ∑ i∈S,ENNReal.ofReal (∫ y,‖czBad f i y‖)*czTailWeight i x

lemma czBadBudget_measurable (f : ℝ→ℂ) (S : Finset CZInterval) : Measurable (czBadBudget f S) :=
  Finset.measurable_fun_sum _ (fun i _=>measurable_const.mul (czTailWeight_measurable i))

lemma czBadBudget_int {f : ℝ→ℂ} (hf : Integrable f) (S : Finset CZInterval)
    (hi : ∀ i∈S,0<czHalf i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) :
    (∫⁻ x,czBadBudget f S x)≤4*ENNReal.ofReal (∫ x,‖f x‖) := by
  unfold czBadBudget
  rw [lintegral_finsetSum S (f:=fun i x=>ENNReal.ofReal (∫ y,‖czBad f i y‖)*czTailWeight i x) (fun i _=>measurable_const.mul (czTailWeight_measurable i))]
  have HE (i : CZInterval) (hi' : i∈S) : (∫⁻ x,ENNReal.ofReal (∫ y,‖czBad f i y‖)*czTailWeight i x)=
      ENNReal.ofReal (2*(∫ y,‖czBad f i y‖)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,czTailWeight_mass i (hi i hi'),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,mul_comm]
  rw [Finset.sum_congr rfl HE,← ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (by norm_num) (integral_nonneg fun x=>norm_nonneg (czBad f i x))),
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  apply ENNReal.ofReal_le_ofReal
  have hB := Finset.sum_le_sum (fun i hi'=>czBad_mass_bound hf i (by unfold czLength; have H := hi i hi'; unfold czHalf at H; linarith))
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum] at hB
  linarith [czMass_sum_bound hf S hd]

end
end R411

end

/-! ## R411.ScalarCZWeak -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3400000

def czExceptional (S : Finset CZInterval) : Set ℝ := ⋃ i∈S,Icc (czCenter i-2*czHalf i) (czCenter i+2*czHalf i)

lemma czExceptional_mass {f : ℝ→ℂ} (hf : Integrable f) {α : ℝ} (hα : 0<α) (S : Finset CZInterval)
    (hi : ∀ i∈S,0<czHalf i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j))
    (hheavy : ∀ i∈S,α*czLength i<czMass f i) :
    volume (czExceptional S)≤ENNReal.ofReal (2*(∫ x,‖f x‖)/α) := by
  have H := measure_biUnion_finset_le (μ:=volume) S (fun i=>Icc (czCenter i-2*czHalf i) (czCenter i+2*czHalf i))
  have H' : ∑ i∈S,α*czLength i≤∫ x,‖f x‖ := (Finset.sum_le_sum (fun i hi'=>(hheavy i hi').le)).trans (czMass_sum_bound hf S hd)
  have HE (i : CZInterval) : czCenter i+2*czHalf i-(czCenter i-2*czHalf i)=2*czLength i := by unfold czCenter czHalf czLength; ring
  refine H.trans ?_
  simp_rw [Real.volume_Icc,HE]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi'=>by unfold czLength; have H := hi i hi'; unfold czHalf at H; linarith),← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hα).mpr
  rw [← Finset.mul_sum] at H'
  linarith [mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℝ)≤2)]

lemma czOutside_dist {S : Finset CZInterval} {x : ℝ} (hx : x∉czExceptional S) {i : CZInterval} (hi : i∈S) :
    2*czHalf i<abs (x-czCenter i) := by
  by_contra! H
  have Hp := abs_le.mp H
  exact hx (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,by exact ⟨by linarith [Hp.1],by linarith [Hp.2]⟩⟩⟩)

lemma czBad_point_domination {f : ℝ→ℂ} (hf : Integrable f) (hfm : Measurable f)
    {α : ℝ} (hα : 0<α) (S : Finset CZInterval)
    (hi : ∀ i∈S,0<czHalf i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j))
    (hheavy : ∀ i∈S,czMass f i≤2*α*czLength i)
    {x r : ℝ} (hr : 0<r) (hx : x∉czExceptional S) :
    ‖scalarTail r f x‖ₑ≤‖scalarTail r (czGood f S) x‖ₑ+ENNReal.ofReal (32*α)+czBadBudget f S x := by
  let b (i : CZInterval) := czBad f i
  let g := czGood f S
  let near (i : CZInterval) : Prop := abs (r-abs (x-czCenter i))≤czHalf i
  have hsplit : f=g+(fun y=>∑ i∈S,b i y) := by funext y; simp [g,czGood,b]
  have hL : Integrable (fun y=>∑ i∈S,b i y) := integrable_finsetSum _ (fun i _=>czBad_integrable hf i)
  have hm : Measurable (fun y=>∑ i∈S,b i y) := Finset.measurable_fun_sum _ (fun i _=>czBad_measurable hfm i)
  have Hsplit : scalarTail r f x=scalarTail r g x+∑ i∈S,scalarTail r (b i) x := by
    rw [hsplit,scalarTail_add (czGood_integrable hf S) hL (czGood_measurable hfm S) hm hr]
    unfold scalarTail
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _=> scalarTail_integrable r hr x (czBad_integrable hf i) (czBad_measurable hfm i))]
  have hp (i : CZInterval) (hi' : i∈S) : 0<czLength i := by unfold czLength; have H := hi i hi'; unfold czHalf at H; linarith
  have Hpiece (i : CZInterval) (hi' : i∈S) :
      ‖scalarTail r (b i) x‖ₑ≤
        (if near i then ENNReal.ofReal (8*α) else 0)+
        ENNReal.ofReal (∫ y,‖b i y‖)*czTailWeight i x := by
    have hx' := czOutside_dist hx hi'
    by_cases hn : near i
    · rw [if_pos hn]
      refine (show _≤ENNReal.ofReal (8*α) from ?_).trans le_self_add
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have H := scalarBadTail_near (b i) (czBad_integrable hf i) (czBad_measurable hfm i)
        (czCenter i) (czHalf i) (hi i hi') (fun y hy=>czBad_support f i hy) hr hx'
      have Hb : (∫ y,‖b i y‖)≤8*α*czHalf i := by
        refine (czBad_mass_bound hf i (hp i hi')).trans ?_
        have HH := hheavy i hi'
        unfold czLength czHalf at *
        linarith
      refine H.trans ((mul_le_mul_of_nonneg_left Hb (inv_nonneg.mpr (hi i hi').le)).trans_eq ?_)
      field_simp [(hi i hi').ne']
    · rw [if_neg hn,zero_add]
      have H := scalarBadTail_far (b i) (czBad_integrable hf i) (czBad_measurable hfm i)
        (czCenter i) (czHalf i) (hi i hi') (fun y hy=>czBad_support f i hy) (czBad_mean_zero hf i (hp i hi')) hr hx'
        (lt_of_not_ge hn)
      rw [← ofReal_norm,czTailWeight,indicator_of_mem (show x∈{x : ℝ|2*czHalf i<abs (x-czCenter i)} from hx'),← ENNReal.ofReal_mul (integral_nonneg (fun y=>norm_nonneg (b i y)))]
      exact ENNReal.ofReal_le_ofReal (H.trans_eq (mul_comm _ _))
  have Hcnt : (S.filter near).card≤4 := czNearMultiplicity S (fun i hi'=>by have H := hp i hi'; unfold czLength at H; linarith) hd x r
  rw [Hsplit]
  refine (enorm_add_le _ _).trans ?_
  have Hnorm : ‖∑ i∈S,scalarTail r (b i) x‖ₑ≤∑ i∈S,‖scalarTail r (b i) x‖ₑ := by
    simp_rw [← ofReal_norm,← ENNReal.ofReal_sum_of_nonneg (fun i _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  have HH := Hnorm.trans (Finset.sum_le_sum Hpiece)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at HH
  have Hcnt' : ((S.filter near).card:ℝ≥0∞)≤4 := by exact_mod_cast Hcnt
  have H8 : ((S.filter near).card:ℝ≥0∞)*ENNReal.ofReal (8*α)≤ENNReal.ofReal (32*α) := by
    refine (mul_le_mul_left Hcnt' _).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    congr 1; ring
  exact (add_le_add_right (HH.trans (add_le_add_left H8 _)) _).trans_eq (by rw [← add_assoc]; rfl)

lemma czGood_L2 {f : ℝ→ℂ} (hf : Integrable f) (hfm : Measurable f)
    (S : Finset CZInterval) {α : ℝ} (hα : 0<α) (hb : ∀ x,‖czGood f S x‖≤2*α)
    (hi : ∀ i∈S,0<czLength i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) :
    MemLp (czGood f S) 2 volume ∧ (∫⁻ x,‖czGood f S x‖ₑ^2)≤ENNReal.ofReal (6*α*(∫ x,‖f x‖)) := by
  let g := czGood f S
  have hg := czGood_integrable hf S
  have hgM := czGood_measurable hfm S
  have H : (∫⁻ x,‖g x‖ₑ^2)≤ENNReal.ofReal (6*α*(∫ x,‖f x‖)) := by
    calc
      _ ≤ ∫⁻ x,ENNReal.ofReal (2*α)*‖g x‖ₑ := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [pow_two,← ofReal_norm (g x)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb x)) _
      _ = ENNReal.ofReal (2*α)*ENNReal.ofReal (∫ x,‖g x‖) := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ofReal_integral_norm_eq_lintegral_enorm hg]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0≤2*α)]
        apply ENNReal.ofReal_le_ofReal
        have HH := mul_le_mul_of_nonneg_left (czGood_mass_bound hf S hi hd) (show 0≤2*α by positivity)
        nlinarith
  refine ⟨(memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr ?_,H⟩
  have HB : (eLpNorm g 2 volume)^2<⊤ := by
    rw [← ENNReal.rpow_natCast,raw_two_eq hgM.aestronglyMeasurable,eLpNorm']
    rw [← ENNReal.rpow_mul]
    norm_num [ENNReal.rpow_ofNat]
    exact H.trans_lt ENNReal.ofReal_lt_top
  exact ((ENNReal.pow_lt_top_iff.mp HB).resolve_right (by norm_num))

lemma scalarHilbertStar_aemeasurable {f : ℝ→ℂ} (hf : Measurable f) (hfi : Integrable f) :
    AEMeasurable (scalarHilbertStar f) volume := by
  let F := f ∘ scalarLineEquiv.symm
  have hF : Measurable F := hf.comp scalarLineEquiv.symm.continuous.measurable
  have hFL : Integrable F volume := (scalarLineEquiv.symm.measurePreserving.integrable_comp hfi.aestronglyMeasurable).mpr hfi
  have hv : scalarLineEquiv 1≠0 := by simp
  have H := actualHilbertMaxTrunc_aemeasurable_all_p (scalarLineEquiv 1) hv hF (by norm_num : 1≤(1:ℝ)) (by norm_num)
    (by unfold actualInputLp actualOutputLp; norm_num; simpa [ofReal_norm] using! (hasFiniteIntegral_iff_enorm.mp hFL.hasFiniteIntegral))
  have H' := (scalarLineEquiv_measure.aemeasurable_comp_iff scalarLineEquiv.toMeasurableEquiv.measurableEmbedding).mpr H
  have HE : actualHilbertMaxTrunc (scalarLineEquiv 1) F ∘ scalarLineEquiv = scalarHilbertStar f := funext (scalarHilbertStar_pullback f)
  rwa [HE] at H'

lemma scalarLevel_markov {g : ℝ→ℝ≥0∞} (hg : AEMeasurable g volume) {t : ℝ} (ht : 0<t) :
    volume {x|ENNReal.ofReal t<g x}≤(∫⁻ x,g x)/ENNReal.ofReal t := by
  exact (measure_mono (show {x|ENNReal.ofReal t<g x}⊆{x|ENNReal.ofReal t≤g x} from fun x hx=>show ENNReal.ofReal t≤g x from (show ENNReal.ofReal t<g x from hx).le)).trans
    (meas_ge_le_lintegral_div hg (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top)

lemma scalarLevel_markov_square {g : ℝ→ℝ≥0∞} (hg : AEMeasurable g volume) {t : ℝ} (ht : 0<t) :
    volume {x|ENNReal.ofReal t<g x}≤(∫⁻ x,g x^2)/ENNReal.ofReal (t^2) := by
  refine (measure_mono (show {x|ENNReal.ofReal t<g x}⊆{x|ENNReal.ofReal (t^2)≤g x^2} from ?_)).trans
    (meas_ge_le_lintegral_div (hg.pow_const 2) (by positivity) ENNReal.ofReal_ne_top)
  intro x hx
  rw [ENNReal.ofReal_pow ht.le]
  change ENNReal.ofReal t<g x at hx
  exact pow_le_pow_left hx.le 2

theorem scalarHilbertStar_weak_compact {f : ℝ→ℂ} (hf : Continuous f) (hcs : HasCompactSupport f)
    (lam : ℝ) (hlam : 0<lam) :
    ENNReal.ofReal lam*volume {x|ENNReal.ofReal lam< scalarHilbertStar f x}≤
      ENNReal.ofReal 10000*ENNReal.ofReal (∫ x,‖f x‖) := by
  let α := lam/1000
  have hα : 0<α := by dsimp [α]; positivity
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hcs
  obtain ⟨S,hi,hd,hm,hg⟩ := czCompactDecomposition hf hcs hα
  let g := czGood f S
  let W := czBadBudget f S
  let M := ∫ x,‖f x‖
  have hM : 0≤M := integral_nonneg (fun x=>norm_nonneg (f x))
  have hgi := czGood_integrable hfi S
  have hgM := czGood_measurable hf.measurable S
  have hgi2 := czGood_L2 hfi hf.measurable S hα hg (fun i hi'=>by unfold czLength; have H:=hi i hi'; unfold czHalf at H; linarith) hd
  have HE := czExceptional_mass hfi hα S hi hd (fun i hi'=>(hm i hi').1)
  have HW := scalarLevel_markov (czBadBudget_measurable f S).aemeasurable (show 0<lam/4 by positivity)
  have HG := scalarLevel_markov_square (scalarHilbertStar_aemeasurable hgM hgi) (show 0<lam/2 by positivity)
  have hW := czBadBudget_int hfi S hi hd
  have hG := (scalarHilbertStar_square_bound hgM hgi2.1).trans (mul_le_mul_right hgi2.2 _)
  have Hsub : {x|ENNReal.ofReal lam< scalarHilbertStar f x}⊆
      czExceptional S∪({x|ENNReal.ofReal (lam/2)< scalarHilbertStar g x}∪{x|ENNReal.ofReal (lam/4)<W x}) := by
    intro x hx
    by_contra H
    have hE : x∉czExceptional S := fun H'=>H (Or.inl H')
    have hG' : scalarHilbertStar g x≤ENNReal.ofReal (lam/2) := le_of_not_gt (fun H'=>H (Or.inr (Or.inl H')))
    have hW' : W x≤ENNReal.ofReal (lam/4) := le_of_not_gt (fun H'=>H (Or.inr (Or.inr H')))
    have HH : scalarHilbertStar f x≤ENNReal.ofReal lam := by
      rw [scalarTail_star_eq]
      apply iSup_le
      intro r
      have H' := czBad_point_domination hfi hf.measurable hα S hi hd (fun i hi'=>(hm i hi').2) r.property hE
      have H'' : ‖scalarTail r.val g x‖ₑ≤ scalarHilbertStar g x := by rw [scalarTail_star_eq]; exact le_iSup (fun r : {r : ℝ//0<r}=>‖scalarTail r.val g x‖ₑ) r
      refine H'.trans ((add_le_add (add_le_add_left (H''.trans hG') _) hW').trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [α]
      linarith
    exact not_lt_of_ge HH hx
  have hWb : volume {x|ENNReal.ofReal (lam/4)<W x}≤ENNReal.ofReal (16*M/lam) := by
    refine HW.trans ((ENNReal.div_le_div_right hW _).trans_eq ?_)
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp [hlam.ne'] <;> ring
  have hGb : volume {x|ENNReal.ofReal (lam/2)< scalarHilbertStar g x}≤ENNReal.ofReal (4000*M/lam) := by
    refine HG.trans ((ENNReal.div_le_div_right hG _).trans ?_)
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤163840),← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [α,M]
    apply (div_le_div_iff₀ (by positivity) hlam).mpr
    have H := mul_nonneg hM (sq_nonneg lam)
    nlinarith
  have hEb : volume (czExceptional S)≤ENNReal.ofReal (2000*M/lam) := HE.trans_eq (by dsimp [α,M]; congr 1; field_simp [hlam.ne'] <;> ring)
  have Hvol := (measure_mono Hsub).trans ((measure_union_le _ _).trans (add_le_add hEb ((measure_union_le _ _).trans (add_le_add hGb hWb))))
  refine (mul_le_mul_right Hvol _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hlam.le,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤10000)]
  apply ENNReal.ofReal_le_ofReal
  field_simp [hlam.ne']
  nlinarith

end
end R411

end

/-! ## R411.MainTwoIngredients -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2900000

lemma scalarTail_diff_bound {f g : ℝ→ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) {r : ℝ} (hr : 0<r) (x : ℝ) :
    ‖scalarTail r f x-scalarTail r g x‖≤r⁻¹*(∫ y,‖f y-g y‖) := by
  rw [← scalarTail_sub hf hg hfm hgm hr,scalarTail,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hf.sub hg).norm.const_mul _)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (sharpTail_norm_le_inv r hr _) (norm_nonneg _)

/-- Genuine scalar weak-(1,1) sharp Hilbert maximal theorem, with all
positive real truncation radii and all measurable integrable complex
inputs. Compact continuous inputs are treated by the explicit finite
dyadic first-hit decomposition, true signed cancellation, and the
at-most-four cut intervals. Passage to arbitrary L¹ uses fixed-radius
uniform approximation and actual level-set liminf. -/
theorem scalarHilbertWeakOne_proved : ScalarHilbertWeakOne := by
  refine ⟨20000,by norm_num,?_⟩
  intro f hf hfi lam hlam
  let M := ∫ x,‖f x‖
  have hM : 0≤M := integral_nonneg (fun x=>norm_nonneg (f x))
  have HE (j : ℕ) : ∃ g : ℝ→ℂ, HasCompactSupport g ∧ (∫ x,‖f x-g x‖)≤abelDelta j ∧ Continuous g ∧ Integrable g :=
    hfi.exists_hasCompactSupport_integral_sub_le (abelDelta_pos j)
  choose G hcs hdiff hcont hint using HE
  have hGmass (j : ℕ) : (∫ x,‖G j x‖)≤M+abelDelta j := by
    have H : (∫ x,‖G j x‖)≤∫ x,‖f x‖+‖f x-G j x‖ := by
      apply integral_mono (hint j).norm (hfi.norm.add (hfi.sub (hint j)).norm)
      intro x
      have H' := norm_sub_le (f x) (f x-G j x)
      simpa only [sub_sub_cancel] using! H'
    rw [integral_add hfi.norm (show Integrable (fun x=>‖f x-G j x‖) volume from (hfi.sub (hint j)).norm)] at H
    exact H.trans (add_le_add_right (hdiff j) M)
  have hconv (r : {r : ℝ//0<r}) (x : ℝ) :
    Tendsto (fun j=> scalarTail r.val (G j) x) atTop (nhds (scalarTail r.val f x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have H (j : ℕ) : ‖scalarTail r.val (G j) x-scalarTail r.val f x‖≤r.val⁻¹*abelDelta j := by
      rw [norm_sub_rev]
      exact (scalarTail_diff_bound hfi (hint j) hf (hcont j).measurable r.property x).trans
        (mul_le_mul_of_nonneg_left (hdiff j) (inv_nonneg.mpr r.property.le))
    exact squeeze_zero (fun _=>norm_nonneg _) H (by simpa using! abelDelta_tendsto.const_mul r.val⁻¹)
  let E (j : ℕ) := {x : ℝ | ENNReal.ofReal (lam/2)< scalarHilbertStar (G j) x}
  have hsub : {x | ENNReal.ofReal lam< scalarHilbertStar f x}⊆⋃ k : ℕ,⋂ j : {j : ℕ//k≤j},E j.val := by
    intro x hx
    change ENNReal.ofReal lam< scalarHilbertStar f x at hx
    rw [scalarTail_star_eq] at hx
    obtain ⟨r,hr⟩ := lt_iSup_iff.mp hx
    have ht : ENNReal.ofReal (lam/2)<‖scalarTail r.val f x‖ₑ :=
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<lam)).mpr (by linarith)).trans hr
    have H := (continuous_enorm.continuousAt.tendsto.comp (hconv r x)).eventually (Ioi_mem_nhds ht)
    obtain ⟨k,hk⟩ := eventually_atTop.mp H
    refine mem_iUnion.mpr ⟨k,mem_iInter.mpr (fun j=>?_ )⟩
    exact lt_of_lt_of_le (hk j.val j.property) (by rw [scalarTail_star_eq]; exact le_iSup (fun t : {r : ℝ//0<r}=>‖scalarTail t.val (G j.val) x‖ₑ) r)
  have hbound (j : ℕ) : volume (E j)≤ENNReal.ofReal (20000*(M+abelDelta j)/lam) := by
    have H := scalarHilbertStar_weak_compact (hcont j) (hcs j) (lam/2) (by positivity)
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (show 0<lam/2 by positivity)).ne' ENNReal.ofReal_ne_top).mp
    refine H.trans ((mul_le_mul_right (ENNReal.ofReal_le_ofReal (hGmass j)) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤10000),← ENNReal.ofReal_mul (by positivity : 0≤lam/2)]
    congr 1
    field_simp [hlam.ne'] <;> ring
  let F (k : ℕ) := ⋂ j : {j : ℕ//k≤j},E j.val
  have hF (k : ℕ) : volume (F k)≤ENNReal.ofReal (20000*M/lam) := by
    have H : ∀ᶠ j : ℕ in atTop,volume (F k)≤ENNReal.ofReal (20000*(M+abelDelta j)/lam) := by
      filter_upwards [eventually_ge_atTop k] with j hj
      exact (measure_mono (iInter_subset (fun j : {j : ℕ//k≤j}=>E j.val) ⟨j,hj⟩)).trans (hbound j)
    have Hlim : Tendsto (fun j=>20000*(M+abelDelta j)/lam) atTop (nhds (20000*M/lam)) := by
      convert ((tendsto_const_nhds.add abelDelta_tendsto).const_mul (20000:ℝ)).div_const lam using 1
      simp
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.continuous_ofReal.continuousAt.tendsto.comp Hlim) H
  have hmono : Monotone F := by
    intro k l hkl x hx
    exact mem_iInter.mpr (fun j=>mem_iInter.mp hx ⟨j.val,hkl.trans j.property⟩)
  have H := (measure_mono hsub).trans (show volume (⋃ k,F k)≤ENNReal.ofReal (20000*M/lam) by rw [hmono.measure_iUnion]; exact iSup_le hF)
  refine (mul_le_mul_right H _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hlam.le]
  rw [← ofReal_integral_norm_eq_lintegral_enorm hfi,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤20000)]
  congr 1
  field_simp [hlam.ne'] <;> rfl

/-- Exact whole three main conclusions now reduced to ONLY the genuine
Chan geometry and Honzik maximal multiplier theorem, both named external
inputs rather than model assumptions. -/
theorem paper_R411_main_from_two_ingredients
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hHonzik : ∀ d : ℕ,2≤d→ActualHonzikLocalBound (d+1)) :
    PaperR411MainTheorems :=
  paper_R411_main_from_three_ingredients hGeom scalarHilbertWeakOne_proved hHonzik

end
end R411

end

/-! ## R411.HonzikEvenMoment -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- Even-binomial coefficient budget for a two-child martingale average.
The sharp factor (2m−1) may be replaced by 2m without changing the
logarithmic rate. This proof is entirely finite. -/
lemma honzikChoose_even_le (m k : ℕ) (hk : k ≤ m) :
    ((2*m).choose (2*k) : ℝ)  ≤  (m.choose k : ℝ)*(2*(m:ℝ))^k := by
  induction k with
  | zero => simp
  | succ k IH =>
    have hk' : k ≤ m := by omega
    have H := IH hk'
    have H1 : ((2*m).choose (2*k+1) : ℝ)*(2*(k:ℝ)+1) =
        ((2*m).choose (2*k) : ℝ)*(2*(m:ℝ)-2*(k:ℝ)) := by
      have hh := Nat.choose_succ_right_eq (2*m) (2*k)
      have hh' : 2*k ≤ 2*m := by omega
      have HC := congrArg (fun n : ℕ=>(n:ℝ)) hh
      push_cast [Nat.cast_sub hh'] at HC
      exact HC
    have H2 : ((2*m).choose (2*k+2) : ℝ)*(2*(k:ℝ)+2) =
        ((2*m).choose (2*k+1) : ℝ)*(2*(m:ℝ)-2*(k:ℝ)-1) := by
      have hh := Nat.choose_succ_right_eq (2*m) (2*k+1)
      have hh' : 2*k+1 ≤ 2*m := by omega
      have HC := congrArg (fun n : ℕ=>(n:ℝ)) hh
      push_cast [Nat.cast_sub hh'] at HC
      linarith
    have H3 : (m.choose (k+1) : ℝ)*((k:ℝ)+1)=(m.choose k : ℝ)*((m:ℝ)-(k:ℝ)) := by
      have hh := Nat.choose_succ_right_eq m k
      have HC := congrArg (fun n : ℕ=>(n:ℝ)) hh
      push_cast [Nat.cast_sub hk'] at HC
      exact HC
    have hD : 0<(2*(k:ℝ)+1)*(2*(k:ℝ)+2) := by positivity
    have hD1 : 0 ≤ 2*(m:ℝ)-2*(k:ℝ) := by
      have H : (k:ℝ) ≤ m := by exact_mod_cast hk'
      linarith
    have hD2 : 0 ≤ 2*(m:ℝ)-2*(k:ℝ)-1 := by
      have H : (k:ℝ)+1 ≤ m := by exact_mod_cast hk
      linarith
    change ((2*m).choose (2*(k+1)) : ℝ)  ≤  _
    rw [show 2*(k+1)=2*k+2 by omega,pow_succ]
    apply le_of_mul_le_mul_right (show _ ≤ _ from ?_) hD
    calc
      _ = ((2*m).choose (2*k) : ℝ)*(2*(m:ℝ)-2*(k:ℝ))*(2*(m:ℝ)-2*(k:ℝ)-1) := by
        linear_combination (2*(k:ℝ)+1)*H2 + (2*(m:ℝ)-2*(k:ℝ)-1)*H1
      _  ≤  (m.choose k : ℝ)*(2*(m:ℝ))^k*(2*(m:ℝ)-2*(k:ℝ))*(2*(m:ℝ)-2*(k:ℝ)-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H hD1) hD2
      _  ≤  (m.choose k : ℝ)*(2*(m:ℝ))^k*(2*(m:ℝ)-2*(k:ℝ))*(2*(m:ℝ)*(2*(k:ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hk0 : 0 ≤ (k:ℝ) := by positivity
        nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) hk0]
      _ = _ := by
        linear_combination -(4*(m:ℝ)*(2*(m:ℝ))^k*(2*(k:ℝ)+1))*H3

lemma honzikSum_pair {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), f i =
      ∑ i ∈ Finset.range m, (f (2*i)+f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m IH =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, IH, Finset.sum_range_succ]
    abel

/-- The scalar moment estimate; valid also for signed real a,b. -/
lemma honzikEven_scalar (m : ℕ) (a b : ℝ) :
    ((a+b)^(2*m)+(a-b)^(2*m))/2 ≤ (a^2+2*(m:ℝ)*b^2)^m := by
  let f : ℕ → ℝ := fun k =>
    (b^k*a^(2*m-k)*((2*m).choose k:ℝ) +
      (-b)^k*a^(2*m-k)*((2*m).choose k:ℝ))/2
  have hEven (i : ℕ) : f (2*i) =
      (b^2)^i*(a^2)^(m-i)*((2*m).choose (2*i):ℝ) := by
    dsimp [f]
    rw [show 2*m-2*i = 2*(m-i) by omega, pow_mul, pow_mul,
      show (-b)^(2*i) = (b^2)^i by rw [pow_mul]; ring_nf]
    ring
  have hOdd (i : ℕ) : f (2*i+1) = 0 := by
    dsimp [f]
    rw [pow_succ (-b), pow_mul (-b),
      show (-b)^2 = b^2 by ring, pow_succ b, pow_mul b]
    ring
  have hExp : ((a+b)^(2*m)+(a-b)^(2*m))/2 =
      ∑ i ∈ Finset.range (m+1),
        (b^2)^i*(a^2)^(m-i)*((2*m).choose (2*i):ℝ) := by
    rw [add_comm a b, sub_eq_add_neg, add_comm a (-b), add_pow, add_pow,
      ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    change ∑ k ∈ Finset.range (2*m+1), f k = _
    rw [Finset.sum_range_succ, honzikSum_pair, hEven, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hEven,hOdd,add_zero]
  rw [hExp, add_comm (a^2), add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have H := honzikChoose_even_le m i hi'
  have h := mul_le_mul_of_nonneg_left H
    (show 0 ≤ (b^2)^i*(a^2)^(m-i) by positivity)
  rw [mul_pow]
  calc
    _ ≤ (b^2)^i*(a^2)^(m-i)*((m.choose i:ℝ)*(2*(m:ℝ))^i) := h
    _ = _ := by ring

/-- Squared even moment: the square of the finite ℓ^{2m} norm. -/
def honzikMomentSq {I : Type*} (m : ℕ) (s : Finset I) (x : I → ℝ) : ℝ :=
  (∑ i ∈ s, (x i)^ (2*m))^(1/(m:ℝ))

lemma honzikMoment_nonneg {I : Type*} (m : ℕ) (s : Finset I) (x : I → ℝ) :
    0 ≤ honzikMomentSq m s x := by
  unfold honzikMomentSq
  exact Real.rpow_nonneg (Finset.sum_nonneg (fun i hi=> by rw [pow_mul]; positivity)) _

lemma honzikSum_even_nonneg {I : Type*} (m : ℕ) (s : Finset I) (x : I → ℝ) :
    0 ≤ ∑ i ∈ s, x i ^ (2*m) := by
  apply Finset.sum_nonneg
  intro i hi
  rw [pow_mul]
  positivity

/-- Strong smoothness at the dyadic midpoint, including empty label set. -/
lemma honzikMoment_midpoint {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (x y : I → ℝ) :
    (honzikMomentSq m s (fun i=>x i+y i)+
      honzikMomentSq m s (fun i=>x i-y i))/2
      ≤ honzikMomentSq m s x+2*(m:ℝ)*honzikMomentSq m s y := by
  let A := ∑ i ∈ s, (x i+y i)^(2*m)
  let B := ∑ i ∈ s, (x i-y i)^(2*m)
  let C := ∑ i ∈ s, ((x i)^2+2*(m:ℝ)*(y i)^2)^m
  have hA : 0 ≤ A := honzikSum_even_nonneg m s _
  have hB : 0 ≤ B := honzikSum_even_nonneg m s _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  have hp0 : 0 ≤ 1/(m:ℝ) := by positivity
  have hp1 : 1/(m:ℝ) ≤ 1 := (div_le_one (by positivity)).2 hmR
  have hconc := Real.concaveOn_rpow hp0 hp1
  have hJ : (1/2:ℝ) • A^(1/(m:ℝ))+(1/2:ℝ) • B^(1/(m:ℝ))
      ≤ ((1/2:ℝ) • A+(1/2:ℝ) • B)^(1/(m:ℝ)) :=
    hconc.2 (show A∈Set.Ici (0:ℝ) from hA) (show B∈Set.Ici (0:ℝ) from hB)
      (by norm_num) (by norm_num) (by norm_num)
  have h1 : (A^(1/(m:ℝ))+B^(1/(m:ℝ)))/2 ≤ ((A+B)/2)^(1/(m:ℝ)) := by
    dsimp only [smul_eq_mul] at hJ
    convert hJ using 1 <;> ring_nf
  have h2 : (A+B)/2 ≤ C := by
    dsimp [A,B,C]
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [← div_eq_mul_inv]
    exact honzikEven_scalar m (x i) (y i)
  have hM := Real.Lp_add_le_of_nonneg s
     (f := fun i=>(x i)^2) (g := fun i=>2*(m:ℝ)*(y i)^2)
     hmR (by intros; positivity) (by intros; positivity)
  simp only [Real.rpow_natCast] at hM
  change C^(1/(m:ℝ)) ≤ _ at hM
  have hX : ∑ i ∈ s, ((x i)^2)^m = ∑ i ∈ s, (x i)^(2*m) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_mul]
  have hY : ∑ i ∈ s, (2*(m:ℝ)*(y i)^2)^m =
      (2*(m:ℝ))^m * ∑ i ∈ s, (y i)^(2*m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,pow_mul]
  rw [hX,hY,Real.mul_rpow (by positivity) (honzikSum_even_nonneg m s y),
    one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega : m≠0), ← one_div] at hM
  unfold honzikMomentSq
  exact h1.trans ((Real.rpow_le_rpow (by positivity) h2 hp0).trans hM)

lemma honzikMoment_coordinate_le {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (x : I → ℝ) (i : I) (hi : i ∈ s) :
    (x i)^2 ≤ honzikMomentSq m s x := by
  unfold honzikMomentSq
  have h := Finset.single_le_sum
    (f := fun j=>x j^(2*m))
    (s:=s) (fun j hj=> show 0≤ x j^(2*m) by rw [pow_mul]; positivity) hi
  change x i^(2*m) ≤ ∑ j∈s, x j^(2*m) at h
  rw [pow_mul] at h
  have H := Real.rpow_le_rpow
    (show 0 ≤ ((x i)^2)^m by positivity) h (show 0 ≤ 1/(m:ℝ) by positivity)
  rwa [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega : m≠0), ← one_div] at H

lemma honzikMoment_bounded {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (x : I → ℝ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ i ∈ s, |x i| ≤ b) :
    honzikMomentSq m s x ≤ (s.card:ℝ)^(1/(m:ℝ))*b^2 := by
  unfold honzikMomentSq
  have H : ∑ i ∈ s, x i^(2*m) ≤ (s.card:ℝ)*(b^2)^m := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have hx := h i hi
    have hAbsSq : |x i|^2 = (x i)^2 := sq_abs _
    rw [← hAbsSq]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have K := Real.rpow_le_rpow (honzikSum_even_nonneg m s x) H
    (show 0 ≤ 1/(m:ℝ) by positivity)
  rwa [Real.mul_rpow (by positivity) (by positivity), one_div,
    Real.pow_rpow_inv_natCast (by positivity) (by omega : m≠0), ← one_div] at K

def honzikTreeEnergy {I : Type*} (m : ℕ) (s : Finset I)
    (g : ℕ → ℕ → I → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (2^k), honzikMomentSq m s (g k j))/((2:ℝ)^k)

def honzikTreeDiff {I : Type*} (g : ℕ → ℕ → I → ℝ) (k j : ℕ) (i : I) : ℝ :=
  (g (k+1) (2*j) i-g (k+1) (2*j+1) i)/2

/-- Exact dyadic tree recursion, with the normalized integral over the root. -/
lemma honzikTree_step {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (g : ℕ → ℕ → I → ℝ) (k : ℕ)
    (hAvg : ∀ j ∈ Finset.range (2^k), ∀ i,
      g k j i = (g (k+1) (2*j) i+g (k+1) (2*j+1) i)/2) :
    honzikTreeEnergy m s g (k+1) ≤ honzikTreeEnergy m s g k+
      2*(m:ℝ)*(∑ j ∈ Finset.range (2^k),
        honzikMomentSq m s (honzikTreeDiff g k j))/((2:ℝ)^k) := by
  have hLocal (j : ℕ) (hj : j ∈ Finset.range (2^k)) :
      (honzikMomentSq m s (g (k+1) (2*j))+
       honzikMomentSq m s (g (k+1) (2*j+1)))/2 ≤
       honzikMomentSq m s (g k j)+2*(m:ℝ)*honzikMomentSq m s (honzikTreeDiff g k j) := by
    have H := honzikMoment_midpoint m hm s (g k j) (honzikTreeDiff g k j)
    have hP : (fun i=>g k j i+honzikTreeDiff g k j i) = g (k+1) (2*j) := by
      funext i
      rw [hAvg j hj i,honzikTreeDiff]
      ring
    have hM : (fun i=>g k j i-honzikTreeDiff g k j i) = g (k+1) (2*j+1) := by
      funext i
      rw [hAvg j hj i,honzikTreeDiff]
      ring
    rwa [hP,hM] at H
  have H := Finset.sum_le_sum hLocal
  unfold honzikTreeEnergy
  rw [pow_succ (2:ℕ), mul_comm (2^k) 2,honzikSum_pair,pow_succ (2:ℝ)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  have h' : ∀ (a b : ℝ), a / (2^k*2) = (a/2)/(2^k) := by
    intro a b
    ring
  rw [h' _ 0]
  have HE : (∑ j ∈ Finset.range (2^k), (honzikMomentSq m s (g (k+1) (2*j))+
        honzikMomentSq m s (g (k+1) (2*j+1))))/2 =
       ∑ j ∈ Finset.range (2^k), (honzikMomentSq m s (g (k+1) (2*j))+
        honzikMomentSq m s (g (k+1) (2*j+1)))/2 := by
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [HE, ← add_div]
  exact div_le_div_of_nonneg_right H (by positivity)

lemma honzikTree_telescope {I : Type*} (m : ℕ) (hm : 1 ≤ m)
    (s : Finset I) (g : ℕ → ℕ → I → ℝ) (K : ℕ)
    (hAvg : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
      g k j i = (g (k+1) (2*j) i+g (k+1) (2*j+1) i)/2) :
    honzikTreeEnergy m s g K ≤ honzikTreeEnergy m s g 0+
      2*(m:ℝ)*∑ k ∈ Finset.range K,
        (∑ j ∈ Finset.range (2^k), honzikMomentSq m s (honzikTreeDiff g k j))/((2:ℝ)^k) := by
  induction K with
  | zero => simp
  | succ K IH =>
    have h0 := IH (fun k hk=>hAvg k (by omega))
    have h1 := honzikTree_step m hm s g K (hAvg K (by omega))
    rw [Finset.sum_range_succ,mul_add]
    rw [mul_div_assoc] at h1
    linarith

def honzikMaxSq {I : Type*} (s : Finset I) (hs : s.Nonempty) (x : I → ℝ) : ℝ :=
  s.sup' hs (fun i=>(x i)^2)

lemma honzikMaxSq_nonneg {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℝ) : 0 ≤ honzikMaxSq s hs x := by
  obtain ⟨i,hi⟩ := hs
  exact (sq_nonneg (x i)).trans (Finset.le_sup' (fun i=>x i^2) hi)

lemma honzikMaxSq_le_moment {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (hs : s.Nonempty) (x : I → ℝ) :
    honzikMaxSq s hs x ≤ honzikMomentSq m s x :=
  Finset.sup'_le hs _ (fun i hi=>honzikMoment_coordinate_le m hm s x i hi)

lemma honzikMoment_le_maxSq {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (hs : s.Nonempty) (x : I → ℝ) :
    honzikMomentSq m s x ≤ (s.card:ℝ)^(1/(m:ℝ))*honzikMaxSq s hs x := by
  have hx := honzikMaxSq_nonneg s hs x
  have H := honzikMoment_bounded m hm s x (Real.sqrt (honzikMaxSq s hs x))
      (Real.sqrt_nonneg _) (fun i hi=>by
        have H := Finset.le_sup' (fun j=>x j^2) hi
        calc
          |x i| = Real.sqrt ((x i)^2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ _ := Real.sqrt_le_sqrt H)
  rwa [Real.sq_sqrt hx] at H

def honzikTreeMaxEnergy {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (g : ℕ → ℕ → I → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (g k j))/((2:ℝ)^k)

lemma honzikTreeMax_le_energy {I : Type*} (m : ℕ) (hm : 1 ≤ m)
    (s : Finset I) (hs : s.Nonempty) (g : ℕ → ℕ → I → ℝ) (k : ℕ) :
    honzikTreeMaxEnergy s hs g k ≤ honzikTreeEnergy m s g k :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j hj=>honzikMaxSq_le_moment m hm s hs (g k j)))
    (by positivity)

/-- Finite dyadic maximum energy with the actual log N cost, not an abstract
square-function hypothesis. The differences are the actual two-child ones. -/
theorem honzikTree_logMax {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (g : ℕ → ℕ → I → ℝ) (K : ℕ)
    (hAvg : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
       g k j i = (g (k+1) (2*j) i+g (k+1) (2*j+1) i)/2) :
    honzikTreeMaxEnergy s hs g K ≤
      (12/Real.log 2)*Real.log (2+(s.card:ℝ))*
       (honzikMaxSq s hs (g 0 0)+∑ k ∈ Finset.range K,
         (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (honzikTreeDiff g k j))/((2:ℝ)^k)) := by
  have hn : 1 ≤ (s.card:ℝ) := by exact_mod_cast hs.card_pos
  obtain ⟨J,hJ,hlog⟩ := katzDepth_log (s.card:ℝ) hn
  let m := J+1
  have hm : 1 ≤ m := by omega
  have hp : (s.card:ℝ)^(1/(m:ℝ)) ≤ 2 := by
    have H : (s.card:ℝ) ≤ (2:ℝ)^m := hJ.trans (by dsimp [m]; rw [pow_succ]; linarith [show 0≤(2:ℝ)^J by positivity])
    have T := Real.rpow_le_rpow (by positivity) H (show 0 ≤ 1/(m:ℝ) by positivity)
    rwa [one_div,Real.pow_rpow_inv_natCast (by norm_num) (by omega : m≠0), ← one_div] at T
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmLog : (m:ℝ) ≤ (3/Real.log 2)*Real.log (2+(s.card:ℝ)) := by
    simpa [m] using! hlog
  have hOne (x : I → ℝ) : honzikMomentSq m s x ≤ 2*honzikMaxSq s hs x :=
    (honzikMoment_le_maxSq m hm s hs x).trans
       (mul_le_mul_of_nonneg_right hp (honzikMaxSq_nonneg s hs x))
  let B := ∑ k ∈ Finset.range K,
        (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (honzikTreeDiff g k j))/((2:ℝ)^k)
  have hB : 0 ≤ B := by
    dsimp [B]
    apply Finset.sum_nonneg
    intro k hk
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun j hj=>honzikMaxSq_nonneg s hs _)
  have hT : ∑ k ∈ Finset.range K,
        (∑ j ∈ Finset.range (2^k), honzikMomentSq m s (honzikTreeDiff g k j))/((2:ℝ)^k)
       ≤ 2*B := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j hj=>hOne _)) (by positivity)
  have h0 : honzikTreeEnergy m s g 0 ≤ 2*honzikMaxSq s hs (g 0 0) := by
    simpa [honzikTreeEnergy] using! hOne (g 0 0)
  have hE := (honzikTreeMax_le_energy m hm s hs g K).trans (honzikTree_telescope m hm s g K hAvg)
  let A := honzikMaxSq s hs (g 0 0)
  have hA : 0 ≤ A := honzikMaxSq_nonneg s hs _
  have hAB := add_nonneg hA hB
  change honzikTreeMaxEnergy s hs g K ≤ (12/Real.log 2)*Real.log (2+(s.card:ℝ))*(A+B)
  calc
    _ ≤ 2*A+2*(m:ℝ)*(2*B) :=
      hE.trans (add_le_add h0 (mul_le_mul_of_nonneg_left hT (by positivity)))
    _ ≤ 4*(m:ℝ)*(A+B) := by
      nlinarith [mul_nonneg (show 0≤(m:ℝ)-1 by linarith) hA]
    _ ≤ 4*((3/Real.log 2)*Real.log (2+(s.card:ℝ)))*(A+B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmLog (by norm_num)) hAB
    _ = _ := by ring

def honzikComplexMaxSq {I : Type*} (s : Finset I) (hs : s.Nonempty) (x : I → ℂ) : ℝ :=
  s.sup' hs (fun i=>‖x i‖^2)

lemma honzikComplexMaxSq_nonneg {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℂ) : 0 ≤ honzikComplexMaxSq s hs x := by
  obtain ⟨i,hi⟩ := hs
  exact (sq_nonneg ‖x i‖).trans (Finset.le_sup' (fun i=>‖x i‖^2) hi)

lemma honzikComplexMaxSq_re_im {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℂ) :
    honzikComplexMaxSq s hs x ≤ honzikMaxSq s hs (fun i=>(x i).re)+
      honzikMaxSq s hs (fun i=>(x i).im) := by
  apply Finset.sup'_le hs
  intro i hi
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hR := Finset.le_sup' (fun j=>(x j).re^2) hi
  have hI := Finset.le_sup' (fun j=>(x j).im^2) hi
  unfold honzikMaxSq
  simpa only [pow_two] using! add_le_add hR hI

lemma honzikComplexMaxSq_re_le {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℂ) :
    honzikMaxSq s hs (fun i=>(x i).re) ≤ honzikComplexMaxSq s hs x := by
  apply Finset.sup'_le hs
  intro i hi
  apply le_trans _ (Finset.le_sup' (fun j=>‖x j‖^2) hi)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

lemma honzikComplexMaxSq_im_le {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℂ) :
    honzikMaxSq s hs (fun i=>(x i).im) ≤ honzikComplexMaxSq s hs x := by
  apply Finset.sup'_le hs
  intro i hi
  apply le_trans _ (Finset.le_sup' (fun j=>‖x j‖^2) hi)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _

def honzikComplexTreeDiff {I : Type*} (g : ℕ → ℕ → I → ℂ) (k j : ℕ) (i : I) : ℂ :=
  (g (k+1) (2*j) i-g (k+1) (2*j+1) i)/2

lemma honzikComplex_div2_re (z : ℂ) : (z/2).re=z.re/2 := by
  rw [Complex.div_re]
  norm_num [Complex.normSq_apply]
  ring

lemma honzikComplex_div2_im (z : ℂ) : (z/2).im=z.im/2 := by
  rw [Complex.div_im]
  norm_num [Complex.normSq_apply]
  ring

/-- The finite log maximum applies to the true complex averages too. -/
theorem honzikComplexTree_logMax {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (g : ℕ → ℕ → I → ℂ) (K : ℕ)
    (hAvg : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
       g k j i = (g (k+1) (2*j) i+g (k+1) (2*j+1) i)/2) :
    (∑ j ∈ Finset.range (2^K), honzikComplexMaxSq s hs (g K j))/((2:ℝ)^K)
      ≤ (24/Real.log 2)*Real.log (2+(s.card:ℝ))*
       (honzikComplexMaxSq s hs (g 0 0)+∑ k ∈ Finset.range K,
         (∑ j ∈ Finset.range (2^k), honzikComplexMaxSq s hs (honzikComplexTreeDiff g k j))/((2:ℝ)^k)) := by
  let gr (k j : ℕ) (i : I) := (g k j i).re
  let gi (k j : ℕ) (i : I) := (g k j i).im
  have hR : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
      gr k j i=(gr (k+1) (2*j) i+gr (k+1) (2*j+1) i)/2 := by
    intro k hk j hj i
    have H := congrArg Complex.re (hAvg k hk j hj i)
    simpa only [honzikComplex_div2_re,Complex.add_re] using! H
  have hI : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
      gi k j i=(gi (k+1) (2*j) i+gi (k+1) (2*j+1) i)/2 := by
    intro k hk j hj i
    have H := congrArg Complex.im (hAvg k hk j hj i)
    simpa only [honzikComplex_div2_im,Complex.add_im] using! H
  have hDr (k j : ℕ) :
      honzikTreeDiff gr k j = fun i=>(honzikComplexTreeDiff g k j i).re := by
    funext i
    simp [honzikTreeDiff,honzikComplexTreeDiff,gr,honzikComplex_div2_re]
  have hDi (k j : ℕ) :
      honzikTreeDiff gi k j = fun i=>(honzikComplexTreeDiff g k j i).im := by
    funext i
    simp [honzikTreeDiff,honzikComplexTreeDiff,gi,honzikComplex_div2_im]
  let C := (12/Real.log 2)*Real.log (2+(s.card:ℝ))
  have hC : 0 ≤ C := by
    have h0 := Real.log_pos (show 1 < (2:ℝ) by norm_num)
    have h1 := Real.log_nonneg (show 1 ≤ 2+(s.card:ℝ) by linarith [show 0≤(s.card:ℝ) by positivity])
    positivity
  let B := honzikComplexMaxSq s hs (g 0 0)+∑ k ∈ Finset.range K,
      (∑ j ∈ Finset.range (2^k), honzikComplexMaxSq s hs (honzikComplexTreeDiff g k j))/((2:ℝ)^k)
  have hBR : honzikMaxSq s hs (gr 0 0)+∑ k ∈ Finset.range K,
       (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (honzikTreeDiff gr k j))/((2:ℝ)^k) ≤ B := by
    apply add_le_add (honzikComplexMaxSq_re_le s hs _)
    apply Finset.sum_le_sum
    intro k hk
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro j hj
    rw [hDr]
    exact honzikComplexMaxSq_re_le s hs _
  have hBI : honzikMaxSq s hs (gi 0 0)+∑ k ∈ Finset.range K,
       (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (honzikTreeDiff gi k j))/((2:ℝ)^k) ≤ B := by
    apply add_le_add (honzikComplexMaxSq_im_le s hs _)
    apply Finset.sum_le_sum
    intro k hk
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro j hj
    rw [hDi]
    exact honzikComplexMaxSq_im_le s hs _
  have hER := (honzikTree_logMax s hs gr K hR).trans (mul_le_mul_of_nonneg_left hBR hC)
  have hEI := (honzikTree_logMax s hs gi K hI).trans (mul_le_mul_of_nonneg_left hBI hC)
  calc
    _ ≤ honzikTreeMaxEnergy s hs gr K+honzikTreeMaxEnergy s hs gi K := by
      unfold honzikTreeMaxEnergy
      rw [← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j hj=>honzikComplexMaxSq_re_im s hs _)) (by positivity)
    _ ≤ C*B+C*B := add_le_add hER hEI
    _ = _ := by dsimp [C,B]; ring

end
end R411

end

/-! ## R411.HonzikSliding -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- The genuine translated interval average in a physical direction. -/
def honzikSlideAvg {n : ℕ} (h : DVec n→ℂ) (v : DVec n) (a : ℝ) (x : DVec n) : ℂ :=
  (∫ t in (0:ℝ)..a, h (x+t•v))/(a:ℂ)

def honzikSlideDiff {n : ℕ} (h : DVec n→ℂ) (v : DVec n) (a : ℝ) (x : DVec n) : ℂ :=
  (honzikSlideAvg h v a x-honzikSlideAvg h v a (x+a•v))/2

lemma honzikSlideAvg_continuous {n : ℕ} {h : DVec n→ℂ} (hh : Continuous h)
    (v : DVec n) (a : ℝ) : Continuous (honzikSlideAvg h v a) := by
  unfold honzikSlideAvg
  have H : Continuous (Function.uncurry (fun (x : DVec n) (t : ℝ)=>h (x+t•v))) := by
    exact hh.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' H 0 a).div_const _

lemma honzikSlideDiff_continuous {n : ℕ} {h : DVec n→ℂ} (hh : Continuous h)
    (v : DVec n) (a : ℝ) : Continuous (honzikSlideDiff h v a) := by
  unfold honzikSlideDiff
  exact ((honzikSlideAvg_continuous hh v a).sub
    ((honzikSlideAvg_continuous hh v a).comp (continuous_id.add continuous_const))).div_const _

/-- The parent average equals the mean of the true two child averages. -/
lemma honzikSlideAvg_split {n : ℕ} {h : DVec n→ℂ} (hh : Continuous h)
    (v : DVec n) (a : ℝ) (ha : 0 < a) (x : DVec n) :
    honzikSlideAvg h v (2*a) x =
      (honzikSlideAvg h v a x+honzikSlideAvg h v a (x+a•v))/2 := by
  have hC : Continuous (fun t : ℝ=>h (x+t•v)) :=
    hh.comp (continuous_const.add (continuous_id.smul continuous_const))
  have H := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ:=volume) 0 a) (hC.intervalIntegrable (μ:=volume) a (2*a))
  have hshift : (∫ t in (0:ℝ)..a, h (x+a•v+t•v)) =
      ∫ t in a..(2*a), h (x+t•v) := by
    simp_rw [add_assoc, ← add_smul, add_comm a]
    simpa only [zero_add,show a+a=2*a by ring] using
      (intervalIntegral.integral_comp_add_right (a:=0) (b:=a) (fun t=>h (x+t•v)) a)
  unfold honzikSlideAvg
  rw [hshift,← H]
  push_cast
  have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp <;> ring

def honzikSlidingTree {n : ℕ} {I : Type*} (h : I→DVec n→ℂ)
    (v : DVec n) (L : ℝ) (x : DVec n) (k j : ℕ) (i : I) : ℂ :=
  honzikSlideAvg (h i) v (L/(2:ℝ)^k) (x+((j:ℝ)*(L/(2:ℝ)^k))•v)

lemma honzikSliding_half (L : ℝ) (k : ℕ) :
    L/(2:ℝ)^k=2*(L/(2:ℝ)^(k+1)) := by
  rw [pow_succ]
  ring

lemma honzikSliding_left {n : ℕ} (v : DVec n) (L : ℝ) (x : DVec n) (k j : ℕ) :
    x+(((2*j:ℕ):ℝ)*(L/(2:ℝ)^(k+1)))•v =
      x+((j:ℝ)*(L/(2:ℝ)^k))•v := by
  push_cast
  rw [honzikSliding_half L k]
  ring_nf

lemma honzikSliding_right {n : ℕ} (v : DVec n) (L : ℝ) (x : DVec n) (k j : ℕ) :
    x+(((2*j+1:ℕ):ℝ)*(L/(2:ℝ)^(k+1)))•v =
      (x+((j:ℝ)*(L/(2:ℝ)^k))•v)+(L/(2:ℝ)^(k+1))•v := by
  push_cast
  rw [honzikSliding_half L k,add_assoc,← add_smul]
  ring_nf

lemma honzikSlidingTree_average {n : ℕ} {I : Type*}
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i))
    (v : DVec n) (L : ℝ) (hL : 0 < L) (x : DVec n) (k j : ℕ) (i : I) :
    honzikSlidingTree h v L x k j i =
      (honzikSlidingTree h v L x (k+1) (2*j) i+
       honzikSlidingTree h v L x (k+1) (2*j+1) i)/2 := by
  unfold honzikSlidingTree
  rw [honzikSliding_left,honzikSliding_right]
  conv_lhs => arg 3; rw [honzikSliding_half L k]
  exact honzikSlideAvg_split (hh i) v _ (by positivity) _

lemma honzikSlidingTree_diff {n : ℕ} {I : Type*} (h : I→DVec n→ℂ)
    (v : DVec n) (L : ℝ) (x : DVec n) (k j : ℕ) :
    honzikComplexTreeDiff (honzikSlidingTree h v L x) k j =
      fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)) (x+((j:ℝ)*(L/(2:ℝ)^k))•v) := by
  funext i
  unfold honzikComplexTreeDiff honzikSlidingTree honzikSlideDiff
  rw [honzikSliding_left,honzikSliding_right]

def honzikFamilyEnergy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>h i x))

lemma honzikFamilyMax_continuous {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) :
    Continuous (fun x=>honzikComplexMaxSq s hs (fun i=>h i x)) := by
  unfold honzikComplexMaxSq
  exact Continuous.finset_sup'_apply hs (fun i hi=>(hh i).norm.pow 2)

lemma honzikFamilyMax_measurable {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) :
    Measurable (fun x=>ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>h i x))) :=
  ENNReal.measurable_ofReal.comp (honzikFamilyMax_continuous s hs h hh).measurable

/-- Integrating over every possible root location removes all dyadic boundary
losses. Every child contributes the same translated integral. -/
lemma honzikShiftedSum_energy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) (k : ℕ)
    (z : ℕ→DVec n) :
    (∫⁻ x, ENNReal.ofReal
      ((∑ j∈ Finset.range (2^k), honzikComplexMaxSq s hs (fun i=>h i (x+z j)))/((2:ℝ)^k))) =
      honzikFamilyEnergy s hs h := by
  let F (x : DVec n) := ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>h i x))
  have hF : Measurable F := honzikFamilyMax_measurable s hs h hh
  have hM (j : ℕ) : Measurable (fun x=>F (x+z j)) := hF.comp (continuous_id.add continuous_const).measurable
  have HE (x : DVec n) :
      ENNReal.ofReal ((∑ j∈ Finset.range (2^k), honzikComplexMaxSq s hs (fun i=>h i (x+z j)))/((2:ℝ)^k))
      = (∑ j∈ Finset.range (2^k),F (x+z j))*(ENNReal.ofReal ((2:ℝ)^k))⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_sum_of_nonneg
      (fun j hj=>honzikComplexMaxSq_nonneg s hs _),div_eq_mul_inv]
  simp_rw [HE]
  rw [lintegral_mul_const _ (Finset.measurable_fun_sum _ (fun j hj=>hM j)),
    lintegral_finsetSum _ (fun j hj=>hM j)]
  have hTrans (j : ℕ) : (∫⁻ (x : DVec n), F (x+z j)) = ∫⁻ x,F x :=
    (measurePreserving_add_right volume (z j)).lintegral_comp hF
  simp_rw [hTrans,Finset.sum_const,Finset.card_range,nsmul_eq_mul, Nat.cast_pow]
  rw [ENNReal.ofReal_pow (by norm_num),show ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) by norm_num]
  norm_num only [Nat.cast_ofNat]
  rw [mul_comm ((2:ℝ≥0∞)^k) _,← div_eq_mul_inv,ENNReal.mul_div_cancel_right (by positivity) (by finiteness)]
  rfl

lemma honzikSlideRoot_zero {n : ℕ} {I : Type*} (h : I→DVec n→ℂ)
    (v : DVec n) (L : ℝ) (x : DVec n) :
    honzikSlidingTree h v L x 0 0 = fun i=>honzikSlideAvg (h i) v L x := by
  funext i
  simp [honzikSlidingTree]

/-- Finite physical sliding average maximum L² bound, with its actual
signed Haar interval increments; no square-function assumption. -/
theorem honzikSliding_logEnergy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) (v : DVec n)
    (L : ℝ) (hL : 0 < L) (K : ℕ) :
    honzikFamilyEnergy s hs (fun i=>honzikSlideAvg (h i) v (L/(2:ℝ)^K)) ≤
      ENNReal.ofReal ((24/Real.log 2)*Real.log (2+(s.card:ℝ)))*
        (honzikFamilyEnergy s hs (fun i=>honzikSlideAvg (h i) v L)+
          ∑ k∈ Finset.range K,honzikFamilyEnergy s hs
            (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)))) := by
  let C := (24/Real.log 2)*Real.log (2+(s.card:ℝ))
  have hC : 0 ≤ C := by
    have h0 := Real.log_pos (show 1 < (2:ℝ) by norm_num)
    have h1 := Real.log_nonneg (show 1 ≤ 2+(s.card:ℝ) by linarith [show 0≤(s.card:ℝ) by positivity])
    positivity
  let A (x : DVec n) := ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>honzikSlideAvg (h i) v L x))
  let B (k : ℕ) (x : DVec n) := ENNReal.ofReal
      ((∑ j∈ Finset.range (2^k), honzikComplexMaxSq s hs
        (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)) (x+((j:ℝ)*(L/(2:ℝ)^k))•v)))/((2:ℝ)^k))
  let T (x : DVec n) := ENNReal.ofReal
    ((∑ j∈ Finset.range (2^K), honzikComplexMaxSq s hs (fun i=>honzikSlideAvg (h i) v
      (L/(2:ℝ)^K) (x+((j:ℝ)*(L/(2:ℝ)^K))•v)))/((2:ℝ)^K))
  have hA : Measurable A := honzikFamilyMax_measurable s hs _ (fun i=>honzikSlideAvg_continuous (hh i) _ _)
  have hB (k : ℕ) : Measurable (B k) := by
    unfold B
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro j hj
    exact ((honzikFamilyMax_continuous s hs _ (fun i=>honzikSlideDiff_continuous (hh i) _ _)).comp
      (continuous_id.add continuous_const)).measurable
  have hP (x : DVec n) : T x ≤ ENNReal.ofReal C*(A x+∑ k∈ Finset.range K,B k x) := by
    have H := honzikComplexTree_logMax s hs (honzikSlidingTree h v L x) K
       (fun k hk j hj i=>honzikSlidingTree_average h hh v L hL x k j i)
    simp_rw [honzikSlidingTree_diff,honzikSlideRoot_zero] at H
    have h := ENNReal.ofReal_le_ofReal H
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add
      (honzikComplexMaxSq_nonneg s hs _) (Finset.sum_nonneg (fun k hk=>div_nonneg
        (Finset.sum_nonneg (fun j hj=>honzikComplexMaxSq_nonneg s hs _)) (by positivity))),
      ENNReal.ofReal_sum_of_nonneg (fun k hk=>div_nonneg
        (Finset.sum_nonneg (fun j hj=>honzikComplexMaxSq_nonneg s hs _)) (by positivity))] at h
    exact h
  have H := lintegral_mono (μ:=volume) hP
  rw [lintegral_const_mul _ (f:=fun x=>A x+∑ k∈Finset.range K,B k x) (hA.add (Finset.measurable_fun_sum _ (fun k hk=>hB k))),
      lintegral_add_left hA,lintegral_finsetSum _ (fun k hk=>hB k)] at H
  have hT : (∫⁻ x,T x) = honzikFamilyEnergy s hs (fun i=>honzikSlideAvg (h i) v (L/(2:ℝ)^K)) :=
    honzikShiftedSum_energy s hs _ (fun i=>honzikSlideAvg_continuous (hh i) _ _) _ _
  have hBk (k : ℕ) : (∫⁻ x,B k x) =
      honzikFamilyEnergy s hs (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1))) :=
    honzikShiftedSum_energy s hs _ (fun i=>honzikSlideDiff_continuous (hh i) _ _) _ _
  rw [hT] at H
  simp_rw [hBk] at H
  exact H

/-- Normalize the averaging interval to [0,1], so the zero-scale limit is
ordinary continuity (not a Lebesgue differentiation assumption). -/
lemma honzikSlideAvg_normalized {n : ℕ} (h : DVec n→ℂ)
    (v : DVec n) (a : ℝ) (ha : 0 < a) (x : DVec n) :
    honzikSlideAvg h v a x = ∫ t in (0:ℝ)..1, h (x+(a*t)•v) := by
  have H := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun t=>h (x+t•v)) ha.ne'
  simp only [mul_zero,mul_one] at H
  rw [H,honzikSlideAvg,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

lemma honzikSlideAvg_tendsto {n : ℕ} {h : DVec n→ℂ} (hh : Continuous h)
    (v : DVec n) (L : ℝ) (hL : 0 < L) (x : DVec n) :
    Tendsto (fun K : ℕ=>honzikSlideAvg h v (L/(2:ℝ)^K) x) atTop (nhds (h x)) := by
  let F (a : ℝ) := ∫ t in (0:ℝ)..1, h (x+(a*t)•v)
  have hFc : Continuous (Function.uncurry (fun a t : ℝ=>h (x+(a*t)•v))) :=
    hh.comp (continuous_const.add ((continuous_fst.mul continuous_snd).smul continuous_const))
  have hF : Continuous F :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 1
  have h0 : F 0 = h x := by simp [F]
  have H := (hF.tendsto 0).comp
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)) :
        Tendsto (fun K : ℕ=>L/(2:ℝ)^K) atTop (nhds 0))
  rw [h0] at H
  convert H using 1
  funext K
  exact honzikSlideAvg_normalized h v _ (by positivity) x

/-- Finite family energy is lower semicontinuous under pointwise convergence,
via genuine Fatou and the continuous finite complex maximum. -/
lemma honzikFamilyEnergy_liminf {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (g : ℕ→I→DVec n→ℂ) (hg : ∀ k i,Continuous (g k i)) (h : I→DVec n→ℂ)
    (hlim : ∀ i x,Tendsto (fun k=>g k i x) atTop (nhds (h i x))) :
    honzikFamilyEnergy s hs h ≤ liminf (fun k=>honzikFamilyEnergy s hs (g k)) atTop := by
  let G (k : ℕ) (x : DVec n) := ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>g k i x))
  have hG (k : ℕ) : Measurable (G k) := honzikFamilyMax_measurable s hs _ (hg k)
  have H := lintegral_liminf_le (μ:=volume) (u:=atTop) hG
  have hPt (x : DVec n) : liminf (fun k=>G k x) atTop =
      ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>h i x)) := by
    let M (z : I→ℂ) := ENNReal.ofReal (honzikComplexMaxSq s hs z)
    have hM : Continuous M := ENNReal.continuous_ofReal.comp
      (Continuous.finset_sup'_apply hs (fun i hi=>(continuous_apply i).norm.pow 2))
    have hT : Tendsto (fun k=>fun i=>g k i x) atTop (nhds (fun i=>h i x)) :=
      tendsto_pi_nhds.2 (fun i=>hlim i x)
    exact ((hM.tendsto _).comp hT).liminf_eq
  simpa only [hPt,honzikFamilyEnergy,G] using! H

/-- Countably many exact dyadic sliding differences bound the true physical
family for any root length L, with log of the finite family size. -/
theorem honzikSliding_logEnergy_all {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) (v : DVec n)
    (L : ℝ) (hL : 0 < L) :
    honzikFamilyEnergy s hs h ≤
      ENNReal.ofReal ((24/Real.log 2)*Real.log (2+(s.card:ℝ)))*
        (honzikFamilyEnergy s hs (fun i=>honzikSlideAvg (h i) v L)+
          ∑' k : ℕ,honzikFamilyEnergy s hs
            (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)))) := by
  let g (K : ℕ) (i : I) := honzikSlideAvg (h i) v (L/(2:ℝ)^K)
  have H := honzikFamilyEnergy_liminf s hs g (fun k i=>honzikSlideAvg_continuous (hh i) _ _) h
    (fun i x=>honzikSlideAvg_tendsto (hh i) v L hL x)
  apply H.trans
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  filter_upwards with K
  apply (honzikSliding_logEnergy s hs h hh v L hL K).trans
  gcongr
  exact ENNReal.sum_le_tsum _

/-- The actual product Haar square-energy, including one coarse term in each
coordinate. Recursive order explicitly tracks every mixed average/difference. -/
def honzikProductEnergy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty) :
    List (DVec n × ℝ)→(I→DVec n→ℂ)→ℝ≥0∞
  | [],h=>honzikFamilyEnergy s hs h
  | (v,L)::ds,h=>
      honzikProductEnergy s hs ds (fun i=>honzikSlideAvg (h i) v L)+
      ∑' k : ℕ,honzikProductEnergy s hs ds (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)))

/-- Physical multiparameter log^dimension energy receiver. Each recursive
factor is a genuine one-direction average/difference, regardless of direction
geometry. This does not yet assert the Fourier-side uniform energy budget. -/
theorem honzikProduct_logEnergy {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (ds : List (DVec n × ℝ)) (hds : ∀ d ∈ ds,0 < d.2)
    (h : I→DVec n→ℂ) (hh : ∀ i,Continuous (h i)) :
    honzikFamilyEnergy s hs h ≤
      (ENNReal.ofReal ((24/Real.log 2)*Real.log (2+(s.card:ℝ))))^ds.length*
        honzikProductEnergy s hs ds h := by
  let C := ENNReal.ofReal ((24/Real.log 2)*Real.log (2+(s.card:ℝ)))
  induction ds generalizing h with
  | nil => simp [honzikProductEnergy]
  | cons d ds IH =>
    obtain ⟨v,L⟩ := d
    have hL := hds (v,L) (by simp)
    have hd (d : DVec n × ℝ) (hd : d ∈ ds) : 0 < d.2 := hds _ (by simp [hd])
    have H := honzikSliding_logEnergy_all s hs h hh v L hL
    have hA := IH hd (fun i=>honzikSlideAvg (h i) v L)
      (fun i=>honzikSlideAvg_continuous (hh i) _ _)
    have hB (k : ℕ) := IH hd (fun i=>honzikSlideDiff (h i) v (L/(2:ℝ)^(k+1)))
      (fun i=>honzikSlideDiff_continuous (hh i) _ _)
    change _ ≤ C^(ds.length+1)*_
    rw [honzikProductEnergy,pow_succ, mul_comm (C^ds.length) C,
      mul_assoc, mul_add, ← ENNReal.tsum_mul_left]
    exact H.trans (mul_le_mul_right (add_le_add hA (ENNReal.tsum_le_tsum hB)) C)

end
end R411

end

/-! ## R411.HonzikFourierCore -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- All smooth compactly supported test functions belong to the actual
Schwartz core, by compactness of the support of each derivative. -/
def honzikCompactSchwartz {n : ℕ} (h : DVec n→ℂ) (hD : ContDiff ℝ (↑(⊤ : ℕ∞)) h)
    (hS : HasCompactSupport h) : 𝓢(DVec n,ℂ) where
  toFun := h
  smooth' := hD
  decay' := by
    intro k j
    have hCS := hS.iteratedFDeriv (𝕜:=ℝ) j
    let F (x : DVec n) := ‖x‖^k*‖iteratedFDeriv ℝ j h x‖
    have hF : Continuous F := continuous_norm.pow k |>.mul
      ((hD.continuous_iteratedFDeriv (show (j:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) from by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).norm)
    obtain ⟨C,hC⟩ := hCS.isCompact.exists_bound_of_continuousOn hF.continuousOn
    refine ⟨max C 0,?_⟩
    intro x
    change F x ≤ max C 0
    by_cases hx : x∈tsupport (iteratedFDeriv ℝ j h)
    · have H := hC x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [F]; positivity)] at H
      exact H.trans (le_max_left _ _)
    · have h0 : iteratedFDeriv ℝ j h x = 0 := by
        exact not_not.mp (fun hc=>hx (subset_closure (show x∈Function.support (iteratedFDeriv ℝ j h) from hc)))
      simp [F,h0]

lemma honzikInverse_continuous {n : ℕ} {w : DInput n} (hw : Integrable w) :
    Continuous (𝓕⁻ w) := by
  have hc : Integrable (fun x=> star (w x)) :=
    hw.norm.mono' (continuous_star.comp_aestronglyMeasurable hw.1) (by filter_upwards; simp)
  have H : Continuous (𝓕 (fun x=> star (w x))) :=
    VectorFourier.fourierIntegral_continuous (L:=innerₗ (DVec n))
     Real.continuous_fourierChar continuous_inner hc
  have hE : (𝓕⁻ w) = fun x=> star (𝓕 (fun y=> star (w y)) x) := by
    funext x
    rw [actual_fourier_conj_inverse,star_star]
  rw [hE]
  exact H.star

/-- Strong compatibility of inverse Fourier pointwise integral with completed
L² for every integrable L² frequency input. No a priori L² bound for the
pointwise inverse is required. This uses distribution test uniqueness. -/
theorem honzikInverse_ae {n : ℕ} {w : DInput n} (hw : Integrable w)
    (hw2 : MemLp w 2 volume) :
    (𝓕⁻ w) =ᵐ[volume] (actualFourierL2 n).symm (hw2.toLp w) := by
  let U := (actualFourierL2 n).symm (hw2.toLp w)
  apply ae_eq_of_integral_contDiff_smul_eq
     (honzikInverse_continuous hw).locallyIntegrable ((Lp.memLp U).locallyIntegrable (by norm_num))
  intro g hg hs
  let gc : DVec n→ℂ := fun x=>(g x:ℂ)
  have hgc : ContDiff ℝ (↑(⊤ : ℕ∞)) gc := Complex.ofRealCLM.contDiff.comp hg
  have hgs : HasCompactSupport gc := HasCompactSupport.of_support_subset_isCompact hs.isCompact
    (fun x hx=> subset_closure (show x∈Function.support g from by
      intro h0; exact hx (by simp [gc,h0])))
  let G := honzikCompactSchwartz gc hgc hgs
  have hGstar (x : DVec n) : star (G x) = (g x:ℂ) := by
    change star ((g x:ℂ)) = _
    simp
  have H := (actualFourierL2 n).inner_map_map (schwartzEmbed n G) U
  rw [LinearIsometryEquiv.apply_symm_apply,actualFourierL2_on_schwartz] at H
  simp only [L2.inner_def,RCLike.inner_apply] at H
  let GF := SchwartzMap.fourierTransformCLM ℂ G
  have hHfreq :
      (∫ ξ, hw2.toLp w ξ * star ((schwartzEmbed n GF) ξ)) =
      ∫ ξ, w ξ * star (𝓕 (⇑G) ξ) := by
    apply integral_congr_ae
    filter_upwards [hw2.coeFn_toLp,GF.coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2
    change hw2.toLp w ξ * star (GF.toLp 2 volume ξ)=_
    rw [h1,h2]
    rfl
  have hHphys :
      (∫ x,U x*star ((schwartzEmbed n G) x)) = ∫ x,g x•U x := by
    apply integral_congr_ae
    filter_upwards [G.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
    change U x * star (G.toLp 2 volume x)=_
    rw [hx,hGstar,Complex.real_smul,mul_comm]
  change (∫ ξ,hw2.toLp w ξ*star ((schwartzEmbed n GF) ξ)) =
    ∫ x,U x*star ((schwartzEmbed n G) x) at H
  rw [hHfreq,hHphys] at H
  rw [← H]
  have hwc : Integrable (fun x=> star (w x)) :=
    hw.norm.mono' (continuous_star.comp_aestronglyMeasurable hw.1) (by filter_upwards; simp)
  have hb := actual_fourier_bilinear hwc G.integrable
  have hConj := congrArg (starRingEnd ℂ) hb
  rw [← integral_conj, ← integral_conj] at hConj
  simp only [map_mul,star_star] at hConj
  simp only [actual_fourier_conj_inverse,star_star] at hConj
  change (∫ x,star (star (𝓕⁻ w x))*star (G x)) =
    ∫ x,star (star (w x))*star (𝓕 (⇑G) x) at hConj
  simp_rw [star_star,hGstar] at hConj
  simpa only [Complex.real_smul,mul_comm] using! hConj

end
end R411

end

/-! ## R411.HonzikPhase -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def honzikPhase (r : ℝ) : ℂ := Complex.exp ((2*Real.pi*r:ℝ)*Complex.I)

@[simp] lemma honzikPhase_norm (r : ℝ) : ‖honzikPhase r‖=1 := by
  rw [honzikPhase,Complex.norm_exp]
  simp

lemma honzikPhase_continuous : Continuous honzikPhase := by
  unfold honzikPhase
  fun_prop

lemma honzikPhase_add (r t : ℝ) : honzikPhase (r+t)=honzikPhase r*honzikPhase t := by
  unfold honzikPhase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

def honzikAvgPhase (a t : ℝ) : ℂ := (∫ s in (0:ℝ)..a,honzikPhase (s*t))/(a:ℂ)

def honzikDiffPhase (a t : ℝ) : ℂ := (1-honzikPhase (a*t))*honzikAvgPhase a t/2

lemma honzikAvgPhase_continuous (a : ℝ) : Continuous (honzikAvgPhase a) := by
  unfold honzikAvgPhase
  have hC : Continuous (Function.uncurry (fun t s : ℝ=>honzikPhase (s*t))) :=
    honzikPhase_continuous.comp (continuous_snd.mul continuous_fst)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hC 0 a).div_const _

lemma honzikDiffPhase_continuous (a : ℝ) : Continuous (honzikDiffPhase a) := by
  unfold honzikDiffPhase
  exact ((continuous_const.sub (honzikPhase_continuous.comp (continuous_const.mul continuous_id))).mul
    (honzikAvgPhase_continuous a)).div_const _

lemma honzikAvgPhase_norm_le {a : ℝ} (ha : 0 < a) (t : ℝ) : ‖honzikAvgPhase a t‖ ≤ 1 := by
  rw [honzikAvgPhase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_le_one ha]
  have H := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=fun s=>honzikPhase (s*t)) ha.le
  simpa using! H

lemma honzikAvgPhase_exact {a t : ℝ} (ha : 0 < a) (ht : t≠0) :
    honzikAvgPhase a t = (honzikPhase (a*t)-1)/((2*Real.pi*t*a:ℝ)*Complex.I) := by
  let c : ℂ := (2*Real.pi*t:ℝ)*Complex.I
  have hc : c≠0 := by dsimp [c]; exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by positivity : 2*Real.pi≠0) ht) Complex.I_ne_zero
  have hE (s : ℝ) : honzikPhase (s*t)=Complex.exp (c*s) := by unfold honzikPhase c; push_cast; congr 1; ring
  unfold honzikAvgPhase
  simp_rw [hE]
  rw [integral_exp_mul_complex hc,Complex.ofReal_zero,mul_zero,Complex.exp_zero,div_div]
  rw [← hE]
  congr 1
  dsimp [c]
  push_cast
  ring

lemma honzikAvgPhase_decay {a t : ℝ} (ha : 0 < a) (ht : t≠0) :
    ‖honzikAvgPhase a t‖ ≤ (Real.pi*a* |t|)⁻¹ := by
  rw [honzikAvgPhase_exact ha ht,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,abs_of_pos ha]
  have hD : 0 < Real.pi*a* |t| := by positivity
  have H := norm_sub_le (honzikPhase (a*t)) (1:ℂ)
  rw [honzikPhase_norm,norm_one] at H
  apply (div_le_iff₀ (show 0<2*Real.pi* |t| * a by positivity)).2
  calc
    _ ≤ 2 := by linarith [H]
    _ = (Real.pi*a* |t|)⁻¹*(2*Real.pi* |t| * a) := by field_simp <;> ring

lemma honzikPhase_sub_one_small {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖1-honzikPhase (a*t)‖ ≤ 2*Real.pi*a* |t| := by
  by_cases ht : t=0
  · simp [ht,honzikPhase]
  · have H := honzikAvgPhase_norm_le ha t
    rw [honzikAvgPhase_exact ha ht,norm_div,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs] at H
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,abs_of_pos ha] at H
    rw [norm_sub_rev]
    have h := (div_le_one (show 0<2*Real.pi* |t| * a by positivity)).mp H
    linarith

lemma honzikDiffPhase_norm_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖honzikDiffPhase a t‖ ≤ ‖honzikAvgPhase a t‖ := by
  have H := norm_sub_le (1:ℂ) (honzikPhase (a*t))
  rw [norm_one,honzikPhase_norm] at H
  rw [honzikDiffPhase,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  linarith [mul_le_mul_of_nonneg_right H (norm_nonneg (honzikAvgPhase a t))]

lemma honzikDiffPhase_small {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖honzikDiffPhase a t‖ ≤ Real.pi*a* |t| := by
  rw [honzikDiffPhase,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have H := mul_le_mul (honzikPhase_sub_one_small ha t) (honzikAvgPhase_norm_le ha t)
      (norm_nonneg _) (by positivity)
  linarith

lemma honzikPhase_mul_integrable {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (a : ℝ) (ha : 0 < a) :
    Integrable (fun ξ=>honzikAvgPhase a (inner ℝ ξ v)*w ξ) :=
  hw.bdd_mul (c:=1) ((honzikAvgPhase_continuous a).comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    (ae_of_all _ (fun ξ=>honzikAvgPhase_norm_le ha _))

lemma honzikDiff_mul_integrable {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (a : ℝ) (ha : 0 < a) :
    Integrable (fun ξ=>honzikDiffPhase a (inner ℝ ξ v)*w ξ) :=
  hw.bdd_mul (c:=1) ((honzikDiffPhase_continuous a).comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    (ae_of_all _ (fun ξ=>(honzikDiffPhase_norm_le ha _).trans (honzikAvgPhase_norm_le ha _)))

/-- Exact physical sliding interval average is the indicated Fourier multiplier
on every integrable frequency density. Fubini is justified by a finite interval
times the L¹ frequency density. -/
lemma honzikSlideAvg_inverse {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (a : ℝ) (ha : 0 < a) :
    honzikSlideAvg (𝓕⁻ w) v a =
      𝓕⁻ (fun ξ=>honzikAvgPhase a (inner ℝ ξ v)*w ξ) := by
  funext x
  let μ : Measure ℝ := volume.restrict (Ioc 0 a)
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F (s : ℝ) (ξ : DVec n) := honzikPhase (inner ℝ ξ v*s)*honzikPhase (inner ℝ ξ x)*w ξ
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply ((integrable_const (1:ℝ) (μ:=μ)).mul_prod hw.norm).mono'
    · have hC : Continuous (fun p : ℝ×DVec n=>
          honzikPhase (inner ℝ p.2 v*p.1)*honzikPhase (inner ℝ p.2 x)) :=
        (honzikPhase_continuous.comp ((continuous_snd.inner continuous_const).mul continuous_fst)).mul
          (honzikPhase_continuous.comp (continuous_snd.inner continuous_const))
      exact hC.aestronglyMeasurable.mul hw.1.comp_snd
    · filter_upwards with p
      change ‖honzikPhase (inner ℝ p.2 v*p.1)*honzikPhase (inner ℝ p.2 x)*w p.2‖ ≤ 1*‖w p.2‖
      rw [norm_mul,norm_mul,honzikPhase_norm,honzikPhase_norm,mul_one,one_mul]
  have hE (s : ℝ) (ξ : DVec n) :
      Complex.exp ((2*Real.pi*inner ℝ ξ (x+s•v):ℝ)*Complex.I)•w ξ = F s ξ := by
    rw [inner_add_right,real_inner_smul_right,smul_eq_mul]
    change honzikPhase (inner ℝ ξ x+s*inner ℝ ξ v)*w ξ=_
    rw [honzikPhase_add,mul_comm s, mul_comm (honzikPhase (inner ℝ ξ x))]
  unfold honzikSlideAvg
  simp_rw [Real.fourierInv_eq',hE]
  rw [intervalIntegral.integral_of_le ha.le]
  change (∫ s,∫ ξ,F s ξ ∂volume ∂μ)/(a:ℂ)=_
  rw [integral_integral_swap hF,← integral_div]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold F honzikAvgPhase
  rw [intervalIntegral.integral_of_le ha.le]
  simp_rw [mul_assoc,integral_mul_const,mul_comm (inner ℝ ξ v)]
  rw [smul_eq_mul]
  have hP : Complex.exp ((2*(Real.pi*inner ℝ ξ x):ℝ)*Complex.I)=honzikPhase (inner ℝ ξ x) := by
    unfold honzikPhase
    push_cast
    congr 1
    ring
  rw [hP]
  change (∫ s,honzikPhase (s*inner ℝ ξ v) ∂μ)*(honzikPhase (inner ℝ ξ x)*w ξ)/(a:ℂ)=
    honzikPhase (inner ℝ ξ x)*((∫ s,honzikPhase (s*inner ℝ ξ v) ∂μ)/(a:ℂ)*w ξ)
  ring


lemma honzikInverse_translate {n : ℕ} {w : DInput n} (v x : DVec n) :
    𝓕⁻ w (x+v) = 𝓕⁻ (fun ξ=>honzikPhase (inner ℝ ξ v)*w ξ) x := by
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  congr 1
  funext ξ
  simp only [inner_add_right,smul_eq_mul]
  change honzikPhase (_+_)*_=honzikPhase _*(honzikPhase _*_)
  rw [honzikPhase_add,mul_assoc]

lemma honzikInverse_sub {n : ℕ} {w z : DInput n} (hw : Integrable w) (hz : Integrable z)
    (x : DVec n) : 𝓕⁻ w x-𝓕⁻ z x=𝓕⁻ (fun ξ=>w ξ-z ξ) x := by
  simp only [Real.fourierInv_eq',smul_eq_mul,mul_sub]
  rw [integral_sub]
  · exact hw.bdd_mul (c:=1) ((honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable) (ae_of_all _ (fun ξ=>by change ‖honzikPhase _‖≤1; simp))
  · exact hz.bdd_mul (c:=1) ((honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable) (ae_of_all _ (fun ξ=>by change ‖honzikPhase _‖≤1; simp))

lemma honzikSlideDiff_inverse {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (a : ℝ) (ha : 0 < a) :
    honzikSlideDiff (𝓕⁻ w) v a =
      𝓕⁻ (fun ξ=>honzikDiffPhase a (inner ℝ ξ v)*w ξ) := by
  funext x
  unfold honzikSlideDiff
  rw [honzikSlideAvg_inverse hw v a ha,honzikInverse_translate]
  have hW : Integrable (fun ξ=>honzikAvgPhase a (inner ℝ ξ v)*w ξ) :=
    honzikPhase_mul_integrable hw v a ha
  have hZ : Integrable (fun ξ=>honzikPhase (inner ℝ ξ (a•v))*(honzikAvgPhase a (inner ℝ ξ v)*w ξ)) :=
    hW.bdd_mul (c:=1) ((honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
      (ae_of_all _ (fun _=>by simp))
  rw [honzikInverse_sub hW hZ]
  simp only [Real.fourierInv_eq',smul_eq_mul]
  rw [← integral_div]
  congr 1
  funext ξ
  rw [real_inner_smul_right]
  unfold honzikDiffPhase
  ring

end
end R411

end

/-! ## R411.HonzikKernel -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

lemma honzikInverse_memLp {n : ℕ} {w : DInput n} (hw : Integrable w) (hw2 : MemLp w 2 volume) :
    MemLp (𝓕⁻ w) 2 volume :=
  (Lp.memLp ((actualFourierL2 n).symm (hw2.toLp w))).ae_eq (honzikInverse_ae hw hw2).symm

lemma honzikInverse_normSq {n : ℕ} {w : DInput n} (hw : Integrable w) (hw2 : MemLp w 2 volume) :
    (∫ x,‖𝓕⁻ w x‖^2) = ∫ ξ,‖w ξ‖^2 := by
  calc
    _ = ∫ x,‖(actualFourierL2 n).symm (hw2.toLp w) x‖^2 := by
      apply integral_congr_ae
      filter_upwards [honzikInverse_ae hw hw2] with x hx
      rw [hx]
    _ = ‖(actualFourierL2 n).symm (hw2.toLp w)‖^2 := (actualL2_norm_sq_integral _).symm
    _ = ‖hw2.toLp w‖^2 := by rw [LinearIsometryEquiv.norm_map]
    _ = ∫ ξ,‖hw2.toLp w ξ‖^2 := actualL2_norm_sq_integral _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hw2.coeFn_toLp] with ξ hξ
      rw [hξ]

lemma honzikIteratedDerivative_integrable {n N : ℕ} {b : DInput n}
    (hb : ContDiff ℝ N b) (hbS : HasCompactSupport b) (k : ℕ) (hk : k ≤ N) :
    Integrable (iteratedFDeriv ℝ k b) :=
  (hb.continuous_iteratedFDeriv (by exact_mod_cast hk)).integrable_of_hasCompactSupport (hbS.iteratedFDeriv k)

lemma honzikDerivativeComponent_continuous {n N k : ℕ} {b : DInput n}
    (hb : ContDiff ℝ N b) (hk : k ≤ N) (u : Fin k→DVec n) :
    Continuous (fun ξ=>(iteratedFDeriv ℝ k b ξ) u) := by
  have H := hb.continuous_iteratedFDeriv (show (k:WithTop ℕ∞) ≤ N from by exact_mod_cast hk)
  exact H.eval continuous_const

lemma honzikDerivativeComponent_support {n k : ℕ} {b : DInput n} (hS : HasCompactSupport b)
    (u : Fin k→DVec n) : HasCompactSupport (fun ξ=>(iteratedFDeriv ℝ k b ξ) u) :=
  (hS.iteratedFDeriv (𝕜:=ℝ) k).comp_left
    (g:=fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k=>DVec n) ℂ=>M u) (by simp)

lemma honzikDerivativeInverse_norm {n N k : ℕ} {b : DInput n} (hb : ContDiff ℝ N b)
    (hbS : HasCompactSupport b) (hk : k ≤ N) (u : Fin k→DVec n) (y : DVec n) :
    ‖𝓕⁻ (fun ξ=>(iteratedFDeriv ℝ k b ξ) u) y‖ =
      (2*Real.pi)^k*(∏ i, |inner ℝ y (u i)|)*‖𝓕⁻ b y‖ := by
  have hI : ∀ j : ℕ,(j:ℕ∞) ≤ N→Integrable (iteratedFDeriv ℝ j b) :=
    fun j hj=>honzikIteratedDerivative_integrable hb hbS j (by exact_mod_cast hj)
  have H := Real.fourier_iteratedFDeriv (N:=(N:ℕ∞)) hb hI (show (k:ℕ∞) ≤ N by exact_mod_cast hk)
  simp only [Real.fourierInv_eq_fourier_neg]
  rw [← Real.fourier_continuousMultilinearMap_apply (hI k (by exact_mod_cast hk)),H,
    VectorFourier.fourierPowSMulRight_apply,norm_smul,norm_smul,norm_pow,norm_neg,norm_mul,
      Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      show ‖(2:ℂ)‖=2 by norm_num,abs_of_pos Real.pi_pos,Real.norm_eq_abs,Finset.abs_prod]
  simp only [neg_apply,abs_neg]
  have hh : (∏ i : Fin k, |((innerSL ℝ) (-y)) (u i)|) = ∏ i, |inner ℝ y (u i)| := by
    apply Finset.prod_congr rfl
    intro i hi
    change |inner ℝ (-y) (u i)| = _
    rw [inner_neg_left,abs_neg]
  rw [hh]
  ring

/-- Weighted monomial L² mass on the true inverse kernel, from exact
multidimensional integration by parts and L¹∩L² Plancherel. -/
lemma honzikDerivativeInverse_energy {n N k : ℕ} {b : DInput n} (hb : ContDiff ℝ N b)
    (hbS : HasCompactSupport b) (hk : k ≤ N) (u : Fin k→DVec n) :
    Integrable (fun y=>(∏ i, (inner ℝ y (u i))^2)*‖𝓕⁻ b y‖^2) ∧
    (∫ y,(∏ i, (inner ℝ y (u i))^2)*‖𝓕⁻ b y‖^2) =
     ((2*Real.pi)^(2*k))⁻¹ * ∫ ξ, ‖(iteratedFDeriv ℝ k b ξ) u‖^2 := by
  let D (ξ : DVec n) := (iteratedFDeriv ℝ k b ξ) u
  have hC := honzikDerivativeComponent_continuous hb hk u
  have hS := honzikDerivativeComponent_support hbS u
  have hL1 : Integrable D := hC.integrable_of_hasCompactSupport hS
  have hL2 : MemLp D 2 volume := hC.memLp_of_hasCompactSupport hS
  have hF2 := honzikInverse_memLp hL1 hL2
  have hI : Integrable (fun x=>‖𝓕⁻ D x‖^2) := hF2.integrable_norm_pow (by norm_num)
  let C := (2*Real.pi)^(2*k)
  have hC0 : 0 < C := by dsimp [C]; positivity
  have hE (y : DVec n) :
      (∏ i, (inner ℝ y (u i))^2)*‖𝓕⁻ b y‖^2 = C⁻¹*‖𝓕⁻ D y‖^2 := by
    rw [show ‖𝓕⁻ D y‖=(2*Real.pi)^k*(∏ i,|inner ℝ y (u i)|)*‖𝓕⁻ b y‖ from honzikDerivativeInverse_norm hb hbS hk u y,
      mul_pow,mul_pow,← pow_mul,← Finset.prod_pow]
    simp_rw [sq_abs]
    dsimp [C]
    rw [Nat.mul_comm k 2,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  simp_rw [hE]
  refine ⟨hI.const_mul _,?_⟩
  rw [integral_const_mul,honzikInverse_normSq hL1 hL2]

def honzikKernelWeight {n : ℕ} (y : DVec n) : ℝ := ∏ i : Fin n, (1+(y i)^2)

lemma honzikKernelWeight_pos {n : ℕ} (y : DVec n) : 0 < honzikKernelWeight y := by
  unfold honzikKernelWeight
  exact Finset.prod_pos (fun i hi=>by positivity)

lemma honzikKernelWeight_inv_integrable (n : ℕ) :
    Integrable (fun y : DVec n=>(honzikKernelWeight y)⁻¹) := by
  have hI : Integrable (fun y : Fin n→ℝ=>∏ i : Fin n,(1+(y i)^2)⁻¹) :=
    Integrable.fintype_prod (μ:=fun _ : Fin n=>(volume:Measure ℝ)) (fun _=>integrable_inv_one_add_sq)
  have H := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integrable_comp hI.1).2 hI
  change Integrable (fun y : DVec n=>∏ i : Fin n,(1+(y i)^2)⁻¹) at H
  simpa only [honzikKernelWeight,Finset.prod_inv_distrib] using! H

lemma honzikKernelWeight_inv_mass (n : ℕ) :
    (∫ y : DVec n,(honzikKernelWeight y)⁻¹)=Real.pi^n := by
  simp only [honzikKernelWeight,← Finset.prod_inv_distrib]
  change (∫ y : DVec n,(fun z : Fin n→ℝ=>∏ i : Fin n,(1+(z i)^2)⁻¹) (((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm) y))=_
  calc
    _ = ∫ z : Fin n→ℝ,∏ i : Fin n,(1+(z i)^2)⁻¹ :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp' (fun z=>∏ i : Fin n,(1+(z i)^2)⁻¹)
    _ = _ := by
      rw [integral_fin_nat_prod_volume_eq_prod (fun (_ : Fin n) (x : ℝ)=>(1+x^2)⁻¹)]
      simp [integral_univ_inv_one_add_sq]

def honzikMixedBasis {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) : DVec n :=
  EuclideanSpace.single (S.equivFin.symm i).val 1

lemma honzikMixedBasis_prod {n : ℕ} (S : Finset (Fin n)) (y : DVec n) :
    (∏ i : Fin S.card,(inner ℝ y (honzikMixedBasis S i))^2) =
      ∏ j ∈ S,(y j)^2 := by
  simp only [honzikMixedBasis,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial]
  rw [S.equivFin.symm.prod_comp (fun i=> (y i.val)^2)]
  exact Finset.prod_coe_sort S (fun i=> (y i)^2)

lemma honzikKernelWeight_expansion {n : ℕ} (y : DVec n) :
    honzikKernelWeight y = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ j ∈ S,(y j)^2 := by
  unfold honzikKernelWeight
  rw [Finset.prod_congr rfl (fun i hi=>add_comm (1:ℝ) ((y i)^2)),Finset.prod_add]
  simp

/-- Exact product Sobolev kernel energy. Every term is a genuine mixed
first derivative in a distinct subset of coordinates. -/
theorem honzikKernelWeight_energy {n : ℕ} {b : DInput n}
    (hb : ContDiff ℝ n b) (hbS : HasCompactSupport b) :
    Integrable (fun y=>honzikKernelWeight y*‖𝓕⁻ b y‖^2) ∧
    (∫ y,honzikKernelWeight y*‖𝓕⁻ b y‖^2) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
       ((2*Real.pi)^(2*S.card))⁻¹ *
         ∫ ξ, ‖(iteratedFDeriv ℝ S.card b ξ) (honzikMixedBasis S)‖^2 := by
  have hT (S : Finset (Fin n)) :
      Integrable (fun y=>(∏ j ∈ S,(y j)^2)*‖𝓕⁻ b y‖^2) ∧
      (∫ y,(∏ j ∈ S,(y j)^2)*‖𝓕⁻ b y‖^2) =
       ((2*Real.pi)^(2*S.card))⁻¹ *
         ∫ ξ, ‖(iteratedFDeriv ℝ S.card b ξ) (honzikMixedBasis S)‖^2 := by
    have H := honzikDerivativeInverse_energy hb hbS
       (show S.card ≤ n by simpa using! S.card_le_univ) (honzikMixedBasis S)
    simpa only [honzikMixedBasis_prod] using! H
  simp_rw [honzikKernelWeight_expansion,Finset.sum_mul]
  constructor
  · exact integrable_finsetSum _ (fun S hS=>(hT S).1)
  · rw [integral_finsetSum _ (fun S hS=>(hT S).1)]
    exact Finset.sum_congr rfl (fun S hS=>(hT S).2)

lemma honzikKernelWeight_continuous (n : ℕ) : Continuous (honzikKernelWeight (n:=n)) := by
  unfold honzikKernelWeight
  fun_prop

lemma honzikKernelWeight_inv_continuous (n : ℕ) :
    Continuous (fun y : DVec n=>(honzikKernelWeight y)⁻¹) :=
  (honzikKernelWeight_continuous n).inv₀ (fun y=>(honzikKernelWeight_pos y).ne')

lemma honzikKernelWeight_sqrt_cancel {n : ℕ} (y : DVec n) :
    Real.sqrt (honzikKernelWeight y)*Real.sqrt ((honzikKernelWeight y)⁻¹)=1 := by
  rw [← Real.sqrt_mul (honzikKernelWeight_pos y).le,
    mul_inv_cancel₀ (honzikKernelWeight_pos y).ne',Real.sqrt_one]

/-- Finite product Sobolev energy yields the actual inverse kernel L¹. -/
lemma honzikKernel_integrable {n : ℕ} {b : DInput n} (hb : ContDiff ℝ n b)
    (hbS : HasCompactSupport b) : Integrable (𝓕⁻ b) := by
  have hBc := hb.continuous
  have hBI := hBc.integrable_of_hasCompactSupport hbS (μ:=volume)
  have hK := honzikInverse_continuous hBI
  let F (y : DVec n) := Real.sqrt (honzikKernelWeight y)*‖𝓕⁻ b y‖
  let G (y : DVec n) := Real.sqrt ((honzikKernelWeight y)⁻¹)
  have hF : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq (((honzikKernelWeight_continuous n).sqrt.mul hK.norm).aestronglyMeasurable)).2
    change Integrable (fun y=>F y^2)
    simp_rw [F,mul_pow,Real.sq_sqrt (honzikKernelWeight_pos _).le]
    exact (honzikKernelWeight_energy hb hbS).1
  have hG : MemLp G 2 volume := by
    apply (memLp_two_iff_integrable_sq ((honzikKernelWeight_inv_continuous n).sqrt.aestronglyMeasurable)).2
    change Integrable (fun y=>G y^2)
    simp_rw [G,Real.sq_sqrt (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
    exact honzikKernelWeight_inv_integrable n
  have H := hF.integrable_mul hG
  apply (integrable_norm_iff hK.aestronglyMeasurable).1
  convert H using 1
  funext y
  change ‖𝓕⁻ b y‖ = (Real.sqrt (honzikKernelWeight y)*‖𝓕⁻ b y‖)*Real.sqrt ((honzikKernelWeight y)⁻¹)
  rw [mul_right_comm,honzikKernelWeight_sqrt_cancel,one_mul]

lemma honzikKernel_fourier {n : ℕ} {b : DInput n} (hb : ContDiff ℝ n b)
    (hbS : HasCompactSupport b) : 𝓕 (𝓕⁻ b)=b := by
  have hI := honzikKernel_integrable hb hbS
  have H := ((LinearIsometryEquiv.neg ℝ : DVec n≃ₗᵢ[ℝ]DVec n).measurePreserving.integrable_comp hI.aestronglyMeasurable).2 hI
  have hEq : (𝓕⁻ b) ∘ (LinearIsometryEquiv.neg ℝ : DVec n≃ₗᵢ[ℝ]DVec n)=𝓕 b := by
    funext y
    change 𝓕⁻ b (-y)=𝓕 b y
    rw [Real.fourierInv_eq_fourier_neg,neg_neg]
  rw [hEq] at H
  exact hb.continuous.fourier_fourierInv_eq (hb.continuous.integrable_of_hasCompactSupport hbS) H

lemma honzikInverse_bound {n : ℕ} (w : DInput n) (x : DVec n) :
    ‖𝓕⁻ w x‖ ≤ ∫ ξ,‖w ξ‖ := by
  rw [Real.fourierInv_eq']
  have H := norm_integral_le_integral_norm (μ:=volume)
      (fun ξ=>Complex.exp ((2*Real.pi*inner ℝ ξ x:ℝ)*Complex.I)•w ξ)
  simpa only [norm_smul,show ∀ ξ : DVec n,‖Complex.exp ((2*Real.pi*inner ℝ ξ x:ℝ)*Complex.I)‖=1
    from fun ξ=>honzikPhase_norm _,one_mul] using H

/-- Genuine convolution representation for the compact C^n symbol acting on
an arbitrary integrable frequency input. Uses already proved Fourier bilinear
duality and the actual inverse kernel L¹, not a formal convolution premise. -/
lemma honzikKernel_apply {n : ℕ} {b w : DInput n} (hb : ContDiff ℝ n b)
    (hbS : HasCompactSupport b) (hw : Integrable w) (x : DVec n) :
    𝓕⁻ (fun ξ=>b ξ*w ξ) x = ∫ y,𝓕⁻ b y*𝓕⁻ w (x-y) := by
  let g (ξ : DVec n) := honzikPhase (inner ℝ ξ x)*w ξ
  have hg : Integrable g := hw.bdd_mul (c:=1)
    (honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    (ae_of_all _ (fun _=>by simp))
  have H := actual_fourier_bilinear (honzikKernel_integrable hb hbS) hg
  rw [honzikKernel_fourier hb hbS] at H
  have hA (y : DVec n) : 𝓕 g y = 𝓕⁻ w (x-y) := by
    rw [Real.fourier_eq',Real.fourierInv_eq']
    congr 1
    funext ξ
    simp only [g,inner_sub_right,smul_eq_mul]
    rw [show -2*Real.pi*inner ℝ ξ y=2*Real.pi*(-inner ℝ ξ y) by ring]
    change honzikPhase (-inner ℝ ξ y)*(honzikPhase (inner ℝ ξ x)*w ξ)=
      honzikPhase (inner ℝ ξ x-inner ℝ ξ y)*w ξ
    rw [sub_eq_add_neg,honzikPhase_add]
    ring
  simp_rw [hA] at H
  rw [← H,Real.fourierInv_eq']
  congr 1
  funext ξ
  change honzikPhase (inner ℝ ξ x)*(b ξ*w ξ)=b ξ*(honzikPhase (inner ℝ ξ x)*w ξ)
  ring

def honzikKernelReceiver {n : ℕ} (f : DInput n) (x : DVec n) : ℝ :=
  ∫ y,(honzikKernelWeight y)⁻¹*‖f (x-y)‖^2

lemma honzikKernelReceiver_integrable {n : ℕ} {w : DInput n} (hw : Integrable w)
    (x : DVec n) :
    Integrable (fun y=>(honzikKernelWeight y)⁻¹*‖𝓕⁻ w (x-y)‖^2) := by
  let A := ∫ ξ,‖w ξ‖
  have hA : 0 ≤ A := integral_nonneg (fun _=>norm_nonneg _)
  have hC := honzikInverse_continuous hw
  apply ((honzikKernelWeight_inv_integrable n).const_mul (A^2)).mono'
  · exact ((honzikKernelWeight_inv_continuous n).mul ((hC.comp (continuous_const.sub continuous_id)).norm.pow 2)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (honzikKernelWeight_pos y).le) (sq_nonneg _)),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (honzikInverse_bound w _) _) (inv_nonneg.mpr (honzikKernelWeight_pos y).le)

lemma honzikKernelReceiver_nonneg {n : ℕ} (f : DInput n) (x : DVec n) :
    0 ≤ honzikKernelReceiver f x :=
  integral_nonneg (fun y=>mul_nonneg (inv_nonneg.mpr (honzikKernelWeight_pos y).le) (sq_nonneg _))

/-- Pointwise weighted common-kernel estimate, with a real integral output
and exactly the actual inverse-transform multiplier. -/
lemma honzikKernel_pointwise {n : ℕ} {b w : DInput n} (hb : ContDiff ℝ n b)
    (hbS : HasCompactSupport b) (hw : Integrable w) (x : DVec n)
    (B : ℝ) (hB : 0 ≤ B) (hBound : ∫ y,honzikKernelWeight y*‖𝓕⁻ b y‖^2 ≤ B) :
    ‖𝓕⁻ (fun ξ=>b ξ*w ξ) x‖^2 ≤ B*honzikKernelReceiver (𝓕⁻ w) x := by
  let F (y : DVec n) := Real.sqrt (honzikKernelWeight y)*‖𝓕⁻ b y‖
  let G (y : DVec n) := Real.sqrt ((honzikKernelWeight y)⁻¹)*‖𝓕⁻ w (x-y)‖
  have hK := honzikInverse_continuous (hb.continuous.integrable_of_hasCompactSupport hbS)
  have hW := honzikInverse_continuous hw
  have hF : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq (((honzikKernelWeight_continuous n).sqrt.mul hK.norm).aestronglyMeasurable)).2
    change Integrable (fun y=>F y^2)
    simp_rw [F,mul_pow,Real.sq_sqrt (honzikKernelWeight_pos _).le]
    exact (honzikKernelWeight_energy hb hbS).1
  have hG : MemLp G 2 volume := by
    apply (memLp_two_iff_integrable_sq
      (((honzikKernelWeight_inv_continuous n).sqrt.mul ((hW.comp (continuous_const.sub continuous_id)).norm)).aestronglyMeasurable)).2
    change Integrable (fun y=>G y^2)
    simp_rw [G,mul_pow,Real.sq_sqrt (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
    exact honzikKernelReceiver_integrable hw x
  have hE (y : DVec n) : ‖𝓕⁻ b y*𝓕⁻ w (x-y)‖=F y*G y := by
    rw [norm_mul]
    dsimp [F,G]
    calc
      _ = 1*(‖𝓕⁻ b y‖*‖𝓕⁻ w (x-y)‖) := by rw [one_mul]
      _ = _ := by rw [← honzikKernelWeight_sqrt_cancel y]; ring
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two (μ:=volume) (f:=F) (g:=G)
    (Eventually.of_forall (fun y=>by dsimp [F]; positivity))
    (Eventually.of_forall (fun y=>by dsimp [G]; positivity))
    (by simpa using! hF) (by simpa using! hG)
  have hN := norm_integral_le_integral_norm (μ:=volume) (fun y=>𝓕⁻ b y*𝓕⁻ w (x-y))
  simp_rw [hE] at hN
  have hP := hN.trans hHolder
  simp only [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] at hP
  norm_num at hP
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hP
  have hFX : (∫ y,F y^2) = ∫ y,honzikKernelWeight y*‖𝓕⁻ b y‖^2 := by
    simp_rw [F,mul_pow,Real.sq_sqrt (honzikKernelWeight_pos _).le]
  have hGX : (∫ y,G y^2) = honzikKernelReceiver (𝓕⁻ w) x := by
    simp_rw [G,mul_pow,Real.sq_sqrt (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
    rfl
  rw [hFX,hGX] at hP
  have hQ := hP.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hBound) (Real.sqrt_nonneg _))
  have hS := pow_le_pow_left₀ (norm_nonneg _) hQ 2
  rw [mul_pow,Real.sq_sqrt hB,Real.sq_sqrt (honzikKernelReceiver_nonneg _ _)] at hS
  rw [honzikKernel_apply hb hbS hw]
  exact hS

lemma honzikKernelReceiver_lintegral {n : ℕ} {w : DInput n} (hw : Integrable w) :
    (∫⁻ x,ENNReal.ofReal (honzikKernelReceiver (𝓕⁻ w) x)) =
      ENNReal.ofReal (Real.pi^n) * ∫⁻ x,ENNReal.ofReal (‖𝓕⁻ w x‖^2) := by
  let F (x y : DVec n) := ENNReal.ofReal ((honzikKernelWeight y)⁻¹)*
    ENNReal.ofReal (‖𝓕⁻ w (x-y)‖^2)
  have hW := honzikInverse_continuous hw
  have hF : Measurable (Function.uncurry F) :=
    (ENNReal.measurable_ofReal.comp ((honzikKernelWeight_inv_continuous n).comp continuous_snd).measurable).mul
      (ENNReal.measurable_ofReal.comp ((hW.comp (continuous_fst.sub continuous_snd)).norm.pow 2).measurable)
  have hE (x : DVec n) : ENNReal.ofReal (honzikKernelReceiver (𝓕⁻ w) x)=∫⁻ y,F x y := by
    unfold honzikKernelReceiver
    rw [ofReal_integral_eq_lintegral_ofReal (honzikKernelReceiver_integrable hw x) (Eventually.of_forall (fun y=>
      mul_nonneg (inv_nonneg.mpr (honzikKernelWeight_pos y).le) (sq_nonneg _)))]
    simp_rw [F,ENNReal.ofReal_mul (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
  simp_rw [hE]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hT (y : DVec n) : (∫⁻ x,F x y)=ENNReal.ofReal ((honzikKernelWeight y)⁻¹)*
      ∫⁻ x,ENNReal.ofReal (‖𝓕⁻ w x‖^2) := by
    unfold F
    have hM : Measurable (fun x : DVec n=>ENNReal.ofReal (‖𝓕⁻ w (x-y)‖^2)) :=
      ENNReal.measurable_ofReal.comp ((hW.comp (continuous_id.sub continuous_const)).norm.pow 2).measurable
    rw [lintegral_const_mul (μ:=volume) _ hM]
    have H := (measurePreserving_add_right (volume:Measure (DVec n)) (-y)).lintegral_comp
       (ENNReal.measurable_ofReal.comp (hW.norm.pow 2).measurable)
    simpa only [sub_eq_add_neg] using! congrArg (fun z=>ENNReal.ofReal ((honzikKernelWeight y)⁻¹)*z) H
  simp_rw [hT]
  have hM : Measurable (fun y : DVec n=>ENNReal.ofReal ((honzikKernelWeight y)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (honzikKernelWeight_inv_continuous n).measurable
  rw [lintegral_mul_const (μ:=volume) _ hM,
    ← ofReal_integral_eq_lintegral_ofReal (honzikKernelWeight_inv_integrable n)
      (Eventually.of_forall (fun y=>inv_nonneg.mpr (honzikKernelWeight_pos y).le)),
    honzikKernelWeight_inv_mass]

/-- Uniform L² bound for the maximum of any finite family of compact
C^n symbols with a common mixed-derivative energy budget. No dependence on
the number of symbols occurs in this local frequency block bound. -/
theorem honzikKernelFamily_bound {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (b : I→DInput n) (hb : ∀ i ∈ s,ContDiff ℝ n (b i)) (hbS : ∀ i ∈ s,HasCompactSupport (b i))
    (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ i ∈ s,∫ y,honzikKernelWeight y*‖𝓕⁻ (b i) y‖^2 ≤ B)
    {w : DInput n} (hw : Integrable w) (hw2 : MemLp w 2 volume) :
    honzikFamilyEnergy s hs (fun i=>𝓕⁻ (fun ξ=>b i ξ*w ξ)) ≤
      ENNReal.ofReal (B*Real.pi^n)*ENNReal.ofReal (∫ ξ,‖w ξ‖^2) := by
  have hP (x : DVec n) : honzikComplexMaxSq s hs (fun i=>𝓕⁻ (fun ξ=>b i ξ*w ξ) x) ≤
      B*honzikKernelReceiver (𝓕⁻ w) x := Finset.sup'_le hs _
      (fun i hi=>honzikKernel_pointwise (hb i hi) (hbS i hi) hw x B hB (hBound i hi))
  have hM : Measurable (fun x=>ENNReal.ofReal (honzikKernelReceiver (𝓕⁻ w) x)) := by
    have hW := honzikInverse_continuous hw
    let F (x y : DVec n) := ENNReal.ofReal ((honzikKernelWeight y)⁻¹)*
      ENNReal.ofReal (‖𝓕⁻ w (x-y)‖^2)
    have hF : Measurable (Function.uncurry F) :=
      (ENNReal.measurable_ofReal.comp ((honzikKernelWeight_inv_continuous n).comp continuous_snd).measurable).mul
        (ENNReal.measurable_ofReal.comp ((hW.comp (continuous_fst.sub continuous_snd)).norm.pow 2).measurable)
    have hE (x : DVec n) : ENNReal.ofReal (honzikKernelReceiver (𝓕⁻ w) x)=∫⁻ y,F x y := by
      unfold honzikKernelReceiver
      rw [ofReal_integral_eq_lintegral_ofReal (honzikKernelReceiver_integrable hw x) (Eventually.of_forall (fun y=>
        mul_nonneg (inv_nonneg.mpr (honzikKernelWeight_pos y).le) (sq_nonneg _)))]
      simp_rw [F,ENNReal.ofReal_mul (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
    simp_rw [hE]
    exact hF.lintegral_prod_right
  unfold honzikFamilyEnergy
  have H := lintegral_mono (μ:=volume) (fun x=>ENNReal.ofReal_le_ofReal (hP x))
  simp_rw [ENNReal.ofReal_mul hB] at H
  rw [lintegral_const_mul _ hM,honzikKernelReceiver_lintegral hw] at H
  have hL2 := honzikInverse_memLp hw hw2
  rw [← ofReal_integral_eq_lintegral_ofReal (hL2.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
      (Eventually.of_forall (fun x=> sq_nonneg _)),honzikInverse_normSq hw hw2,← mul_assoc,← ENNReal.ofReal_mul hB] at H
  exact H

end
end R411

end
