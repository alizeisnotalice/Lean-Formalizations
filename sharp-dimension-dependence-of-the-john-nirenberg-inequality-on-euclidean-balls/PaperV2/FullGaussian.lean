module

public import PaperV2.Conditioned
public import PaperV2.WideCore
public import PaperV2.GaussianEnvelope
public import EuclideanBallJN.Truncate

@[expose] public section
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal
namespace EuclideanBallJN.PaperV2
noncomputable section
variable {d : ℕ} {g f : Point d → ℝ} {z : Point d} {s t : ℝ}

private theorem gaussian_prob (z : Point d) (ht : 0<t) : IsProbabilityMeasure (gaussian z t) := by
  have he := gaussian_real z ht univ
  rw [heat_univ ht] at he
  have htop : gaussian z t univ ≠ ∞ := by intro hh; simp [Measure.real,hh] at he
  constructor
  rw [←ENNReal.ofReal_toReal htop,←Measure.real,he]; norm_num

private theorem gauss_setIntegral (z : Point d) (ht : 0<t) (E : Set (Point d)) (hE : MeasurableSet E)
    (g : Point d → ℝ) :
    ∫ x in E, g x ∂(gaussian z t) = ∫ x in E, kernel t z x * g x := by
  rw [gaussian,setIntegral_withDensity_eq_setIntegral_toReal_smul (μ:=volume) (f:=fun x => ENNReal.ofReal (kernel t z x))
    (ENNReal.measurable_ofReal.comp (kernel_cont ht z).measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g hE]
  apply setIntegral_congr_fun hE
  intro x _
  change (ENNReal.ofReal (kernel t z x)).toReal • g x = _
  rw [ENNReal.toReal_ofReal (kernel_pos ht z x).le,smul_eq_mul]

private theorem median_mass (ht : 0<t) (hm : Measurable g) {a : ℝ} (ha : NearMedian t z g a) :
    1/2 ≤ (gaussian z t).real {x | |a|-1 ≤ |g x|} := by
  rw [gaussian_real _ ht]
  by_cases hp : 0≤a
  · rw [abs_of_nonneg hp]
    have hc := heat_compl ht z (measurableSet_lt hm (measurable_const (a:=a-1)))
    apply le_trans (b:=heat t z {x | g x < a-1}ᶜ) (by linarith [ha.2])
    apply heat_mono ht z
    intro x hx
    change a-1 ≤ |g x|
    exact (le_of_not_gt hx).trans (le_abs_self _)
  · rw [abs_of_neg (lt_of_not_ge hp)]
    have hc := heat_compl ht z (measurableSet_lt (measurable_const (a:=a)) hm)
    apply le_trans (b:=heat t z {x | a<g x}ᶜ) (by linarith [ha.1])
    apply heat_mono ht z
    intro x hx
    change -a-1 ≤ |g x|
    have hh : g x≤a := le_of_not_gt hx
    linarith [neg_le_abs (g x)]

private theorem median_center_cost (ht : 0<t) (hm : Measurable g) {a : ℝ}
    (ha : NearMedian t z g a) (hI : Integrable g (gaussian z t)) :
    |a| ≤ 1+2*(∫ x, |g x| ∂gaussian z t) := by
  have h1 := median_mass ht hm ha
  have hI' := hI.abs
  have h2 := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg (g x)) hI' (|a|-1)
  by_cases h : 0≤|a|-1
  · nlinarith only [h2,mul_le_mul_of_nonneg_left h1 h]
  · linarith [integral_nonneg (μ:=gaussian z t) (fun x => abs_nonneg (g x))]

private theorem layer_firstMoment {P : Measure (Point d)} [IsFiniteMeasure P] (hi : Integrable g P)
    {a : ℝ} (h : ∀ u : ℝ, 0<u → P.real {x | u < |g x-a|} ≤ 16*exp (-u/1024)) :
    (∫ x, |g x-a| ∂P) ≤ 16384 := by
  have hi' : Integrable (fun x => |g x-a|) P := (hi.sub (integrable_const a)).abs
  rw [hi'.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => abs_nonneg _)]
  have ha : (-1/1024:ℝ)<0 := by norm_num
  have hh := (integrableOn_exp_mul_Ioi ha 0).const_mul (16:ℝ)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg) hh ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    convert h u hu using 1 <;> ring_nf
  · rw [integral_const_mul,integral_exp_mul_Ioi ha]; norm_num

/-- Uniform full-Gaussian oscillation; unlike the conditional result this uses
the genuine global L¹ bound of the zero-extended centered input. -/
theorem uniform_gaussian_aux (hd : 16≤d) (hs : 0<s) (hs' : s≤1/64)
    (hm : Measurable g) (hb : ∃ M, ∀ x, |g x|≤M) (hg : Integrable g volume)
    (hL : (∫ x, |g x|) ≤ (unitBall d).mass)
    (ho : OscOn (Ball.mk z (1/2) (by norm_num)) g) :
    let P := gaussian z (2*s^2/(d:ℝ))
    (∫ x, |g x-∫ y, g y ∂P| ∂P) ≤ 32776 := by
  dsimp only
  let t := 2*s^2/(d:ℝ)
  let P := gaussian z t
  let V := (unitBall d).mass
  let B : Ball d := ⟨z,1/2,by norm_num⟩
  let W := ball z (1/16)
  have hW : MeasurableSet W := measurableSet_ball
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have ht : 0<t := by dsimp [t]; positivity
  letI : IsProbabilityMeasure P := gaussian_prob z ht
  obtain ⟨a,ha⟩ := median_exists ht z hm hb
  obtain ⟨M,hM⟩ := hb
  have hi : Integrable g P := Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall (fun x => by simpa [norm_eq_abs] using hM x))
  have hscale : (d:ℝ)*t ≤ B.radius^2/512 := by
    dsimp [B,t]; rw [mul_div_cancel₀ _ hd0.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0≤1/64+s by linarith)]
  have hcore : W⊆core B := ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num [B]))
  have hwin : ∫ x in W, |g x-a| ∂P ≤ 16384 := by
    apply layer_firstMoment (P:=P.restrict W) (g:=g) (a:=a) hi.restrict
    intro u _
    rw [Measure.real,Measure.restrict_apply' hW,Set.inter_comm,←Measure.real,gaussian_real _ ht]
    refine (heat_mono ht z (inter_subset_inter hcore (Subset.refl _))).trans
      ((core_tail_wide hd ho hm ht hscale ha u).trans ?_)
    linarith [exp_pos (-u/1024)]
  obtain ⟨hcost,hoff⟩ := outside_cost hd0 hs hs' z
  change peak d t*V*heat t z Wᶜ ≤ 1 at hcost
  have hV : 0<V := (unitBall d).mass_pos
  have hpk : 0≤peak d t := (peak_pos _ ht).le
  have hGleb : Integrable (fun x => kernel t z x*|g x|) volume := by
    refine (hg.abs.const_mul (peak d t)).mono' ?_ ?_
    · exact ((kernel_cont ht z).measurable.mul (continuous_abs.measurable.comp hm)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (kernel_pos ht _ _).le (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (kernel_bound ht z x) (abs_nonneg _)
  have hgt : ∫ x, |g x| ∂P ≤ peak d t*V := by
    rw [← setIntegral_univ (μ:=P),gauss_setIntegral _ ht _ MeasurableSet.univ,setIntegral_univ]
    refine (integral_mono hGleb (hg.abs.const_mul _) (fun x => mul_le_mul_of_nonneg_right (kernel_bound ht z x) (abs_nonneg _))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hL hpk
  have hge : ∫ x in Wᶜ, |g x| ∂P ≤ 1 := by
    rw [gauss_setIntegral _ ht _ hW.compl]
    have hh : ∫ x in Wᶜ, kernel t z x*|g x| ≤ ∫ x in Wᶜ, V⁻¹*|g x| := by
      apply setIntegral_mono_on hGleb.integrableOn (hg.abs.const_mul _).integrableOn hW.compl
      intro x hx
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [←one_div]
      exact (le_div_iff₀ hV).mpr (hoff x hx)
    refine hh.trans ?_
    rw [integral_const_mul]
    have hl := setIntegral_le_integral hg.abs (Eventually.of_forall (fun x => abs_nonneg (g x))) (s:=Wᶜ)
    exact (inv_mul_le_iff₀ hV).mpr (by simpa using hl.trans hL)
  have hcenter : |a|≤1+2*peak d t*V := by linarith [median_center_cost ht hm ha hi]
  have houter : ∫ x in Wᶜ, |g x-a| ∂P ≤ 4 := by
    have hh := integral_mono (μ:=P.restrict Wᶜ) ((hi.sub (integrable_const a)).abs.restrict)
      (hi.abs.restrict.add (integrable_const |a|)) (fun x => abs_sub _ _)
    change (∫ x in Wᶜ, |g x-a| ∂P) ≤ ∫ x in Wᶜ, |g x|+|a| ∂P at hh
    rw [integral_add hi.abs.restrict (integrable_const |a|),integral_const,Measure.real,
      Measure.restrict_apply_univ,←Measure.real,gaussian_real _ ht,smul_eq_mul] at hh
    have hw0 := heat_nonneg ht z Wᶜ
    have hw1 := heat_le_one ht z Wᶜ
    nlinarith only [hh,hge,hcost,hw1,mul_le_mul_of_nonneg_left hcenter hw0]
  have hwhole : (∫ x, |g x-a| ∂P) ≤ 16388 := by
    rw [←integral_add_compl (f:=fun x => |g x-a|) hW ((hi.sub (integrable_const a)).abs)]
    linarith
  let m := ∫ x, g x ∂P
  have hI : Integrable (fun x => |g x-a|) P := (hi.sub (integrable_const a)).abs
  have hshift : |m-a| ≤ 16388 := by
    rw [show m-a = ∫ x, g x-a ∂P by rw [integral_sub hi (integrable_const a)]; simp [m]]
    exact abs_integral_le_integral_abs.trans hwhole
  have hfinal : (∫ x, |g x-m| ∂P) ≤ ∫ x, (|g x-a|+|a-m|) ∂P :=
    integral_mono (hi.sub (integrable_const _)).abs (hI.add (integrable_const _))
      (fun x => abs_sub_le (g x) a m)
  rw [integral_add hI (integrable_const |a-m|),integral_const,probReal_univ,one_smul,abs_sub_comm a] at hfinal
  change (∫ x, |g x-m| ∂P) ≤ 32776
  linarith only [hwhole,hshift,hfinal]

def centeredExtension (f : Point d → ℝ) : Point d → ℝ :=
  (unitBall d).region.indicator (fun x => f x - mean (unitBall d) f)

/-- Manuscript Lemma 2.2 with its zero extension, full (unconditioned) Gaussian,
the actual full-Gaussian mean, and the actual complete Euclidean subball tests. -/
theorem full_gaussian_oscillation (hd : 16≤d) (hz : ‖z‖≤1/2) (hs : 0<s)
    (hs' : s≤1/64) (hf : OscOn (unitBall d) f) (hm : Measurable f)
    (hb : ∃ M, ∀ x∈(unitBall d).region, |f x|≤M) :
    let P := gaussian z (2*s^2/(d:ℝ))
    let g := centeredExtension f
    (∫ x, |g x-∫ y, g y ∂P| ∂P) ≤ 32776 := by
  dsimp only
  let U := unitBall d
  let g := centeredExtension f
  let H : Ball d := ⟨z,1/2,by norm_num⟩
  have : NeZero d := ⟨by omega⟩
  have hHU : H.region ⊆ U.region := H.sub_unit.mpr (by dsimp [H]; linarith)
  have hU := hf U (Subset.refl _)
  have hgi : Integrable g volume :=
    (integrable_indicator_iff U.meas).mpr (hU.1.sub (integrable_const _))
  have hgm : Measurable g := (hm.sub measurable_const).indicator U.meas
  obtain ⟨M,hM⟩ := hb
  have hM0 : 0≤M := (abs_nonneg _).trans (hM 0 (by simp [unitBall,Ball.region]))
  have hgb : ∃ M', ∀ x, |g x|≤M' := by
    refine ⟨M+|mean U f|,fun x => ?_⟩
    by_cases hx : x∈U.region
    · change |U.region.indicator (fun y => f y-mean U f) x| ≤ _
      rw [indicator_of_mem hx]
      exact (abs_sub (f x) (mean U f)).trans (add_le_add (hM x hx) (le_refl _))
    · change |U.region.indicator (fun y => f y-mean U f) x| ≤ _
      rw [indicator_of_notMem hx,abs_zero]
      linarith [abs_nonneg (mean U f)]
  have hL : (∫ x, |g x|) ≤ U.mass := by
    have h1 := hU.2
    change mean U (fun x => |f x-mean U f|) ≤ 1 at h1
    rw [mean_eq,div_le_one U.mass_pos] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [←integral_indicator U.meas]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change |U.region.indicator (fun y => f y-mean U f) x| =
      U.region.indicator (fun y => |f y-mean U f|) x
    by_cases hx : x∈U.region <;> simp [hx]
  have hlocal : OscOn H g := by
    intro C hC
    have hCU := hC.trans hHU
    obtain ⟨hi,ho⟩ := hf C hCU
    have hae : g =ᵐ[volume.restrict C.region] (fun x => f x-mean U f) := by
      filter_upwards [ae_restrict_mem C.meas] with x hx
      exact indicator_of_mem (hCU hx) _
    have hmean : mean C g = mean C f - mean U f := by
      calc
        mean C g = mean C (fun x => f x-mean U f) := by rw [mean_eq,mean_eq,integral_congr_ae hae]
        _ = _ := by simpa only [sub_eq_add_neg] using mean_add_const hi (-(mean U f))
    refine ⟨hgi.restrict,?_⟩
    apply le_trans (le_of_eq ?_) ho
    change mean C (fun x => |g x-mean C g|) = mean C (fun x => |f x-mean C f|)
    rw [hmean,mean_eq C (fun x => |g x-(mean C f-mean U f)|),mean_eq C (fun x => |f x-mean C f|)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    congr 1
    rw [hx]
    ring
  exact uniform_gaussian_aux hd hs hs' hgm hgb hgi hL hlocal

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end EuclideanBallJN.PaperV2
