module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Real interpolation of a genuine weighted finite synthesis operator.
This is the elementary distribution-function proof between L¹ and L²,
including the full interior exponent range. It allows a different positive
node weight at every coefficient, as needed when gluing quilt scales. -/
namespace R466.CD
noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

def coeffLarge (c : ι→ℂ) (t : ℝ) : ι→ℂ :=
  fun i=>if t<‖c i‖ then c i else 0

def coeffSmall (c : ι→ℂ) (t : ℝ) : ι→ℂ :=
  fun i=>if t<‖c i‖ then 0 else c i

lemma coeff_split (c : ι→ℂ) (t : ℝ) : coeffLarge c t + coeffSmall c t=c := by
  funext i
  simp only [Pi.add_apply,coeffLarge,coeffSmall]
  split <;> simp

lemma synthesis_tail (μ : Measure α) [IsFiniteMeasure μ]
    (T : (ι→ℂ) →ₗ[ℂ] (α→ℂ)) (w : ι→ℝ)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B) (hw : ∀ i,0≤w i)
    (hInt1 : ∀ c,Integrable (fun x=>‖T c x‖) μ)
    (hInt2 : ∀ c,Integrable (fun x=>‖T c x‖^2) μ)
    (h1 : ∀ c,(∫ x,‖T c x‖ ∂μ) ≤ A*∑i,w i*‖c i‖)
    (h2 : ∀ c,(∫ x,‖T c x‖^2 ∂μ) ≤ B*∑i,w i*‖c i‖^2)
    (c : ι→ℂ) {t : ℝ} (ht : 0<t) :
    μ.real {x | t<‖T c x‖/2} ≤
      ∑i, if t<‖c i‖ then A*w i*‖c i‖/t else B*w i*‖c i‖^2/t^2 := by
  let l := coeffLarge c t
  let s := coeffSmall c t
  have hSplit : ∀ x,T c x=T l x+T s x := by
    intro x
    have h := congrArg T (coeff_split c t)
    have hh := congrFun h x
    simpa [map_add,l,s,Pi.add_apply] using hh.symm
  let L : Set α := {x | t≤‖T l x‖}
  let S : Set α := {x | t^2≤‖T s x‖^2}
  have hIncl : {x | t<‖T c x‖/2} ⊆ L∪S := by
    intro x hx
    by_contra hn
    have hL : ‖T l x‖<t := lt_of_not_ge (fun h=>hn (Or.inl h))
    have hS : ‖T s x‖<t := by
      by_contra h
      have hh:=le_of_not_gt h
      exact hn (Or.inr (by change t^2≤‖T s x‖^2; nlinarith))
    have hTriangle := norm_add_le (T l x) (T s x)
    change t<‖T c x‖/2 at hx
    rw [hSplit x] at hx
    linarith
  have hL : μ.real L ≤ A*(∑i,w i*‖l i‖)/t := by
    apply (le_div_iff₀ ht).2
    calc
      μ.real L*t = t*μ.real L := mul_comm _ _
      _ ≤ ∫x,‖T l x‖ ∂μ := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun x=>norm_nonneg _) (hInt1 l) t
      _ ≤ _ := h1 l
  have hS : μ.real S ≤ B*(∑i,w i*‖s i‖^2)/t^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ht)).2
    calc
      μ.real S*t^2 = t^2*μ.real S := mul_comm _ _
      _ ≤ ∫x,‖T s x‖^2 ∂μ := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun x=>sq_nonneg _) (hInt2 s) (t^2)
      _ ≤ _ := h2 s
  calc
    _ ≤ μ.real (L∪S) := measureReal_mono hIncl
    _ ≤ μ.real L+μ.real S := measureReal_union_le _ _
    _ ≤ _ := add_le_add hL hS
    _ = _ := by
      simp only [Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold l s coeffLarge coeffSmall
      split <;> simp <;> ring_nf <;> simp

lemma positive_rpow_interval {q a : ℝ} (hq : -1<q) (ha : 0≤a) :
    (∫⁻ t in Ioc 0 a, ENNReal.ofReal (t^q)) =
      ENNReal.ofReal (a^(q+1)/(q+1)) := by
  have hI := intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=a) hq
  rw [← ofReal_integral_eq_lintegral_ofReal hI.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht=>Real.rpow_nonneg ht.1.le _),
      ←intervalIntegral.integral_of_le ha,integral_rpow (Or.inl hq)]
  rw [Real.zero_rpow (by linarith),sub_zero]

lemma positive_rpow_tail {q a : ℝ} (hq : q< -1) (ha : 0<a) :
    (∫⁻ t in Ioi a, ENNReal.ofReal (t^q)) =
      ENNReal.ofReal (-a^(q+1)/(q+1)) := by
  rw [←ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hq ha)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht=>Real.rpow_nonneg (ha.trans ht).le _),
    integral_Ioi_rpow_of_lt hq ha]

/-- Primitive integral for the two truncated powers. The strict/non-strict
split is deliberate: the single point of equality has Lebesgue measure zero. -/
lemma weighted_tail_integral {p a A B w : ℝ}
    (hp : 1<p) (hp2 : p<2) (ha : 0≤a) (hA : 0≤A) (hB : 0≤B) (hw : 0≤w) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal
      (if t<a then A*w*a*t^(p-2) else B*w*a^2*t^(p-3))) =
      ENNReal.ofReal ((A/(p-1)+B/(2-p))*w*a^p) := by
  by_cases hz : a=0
  · subst a
    simp [Real.zero_rpow (show p≠0 by linarith)]
  have ha' := lt_of_le_of_ne ha (Ne.symm hz)
  let F : ℝ→ℝ≥0∞ := fun t=>ENNReal.ofReal (A*w*a*t^(p-2))
  let G : ℝ→ℝ≥0∞ := fun t=>ENNReal.ofReal (B*w*a^2*t^(p-3))
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hFG : (fun t:ℝ=>ENNReal.ofReal (if t<a then A*w*a*t^(p-2) else B*w*a^2*t^(p-3))) =
      (Iio a).indicator F + (Ici a).indicator G := by
    funext t
    by_cases ht:t<a
    · simp [Pi.add_apply,Set.indicator,F,G,ht,not_le_of_gt ht]
    · simp [Pi.add_apply,Set.indicator,F,G,ht,le_of_not_gt ht]
  rw [hFG]
  change (∫⁻ t in Ioi 0,(Iio a).indicator F t+(Ici a).indicator G t)=_
  rw [lintegral_add_left (hF.indicator measurableSet_Iio),
    lintegral_indicator measurableSet_Iio,lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Iio,Measure.restrict_restrict measurableSet_Ici]
  have hEq1 : Iio a ∩ Ioi 0 = Ioo 0 a := by ext t; simp [and_comm]
  have hEq2 : Ici a ∩ Ioi 0 = Ici a := inter_eq_left.mpr (fun t ht=>ha'.trans_le ht)
  rw [hEq1,hEq2]
  have hR1 : volume.restrict (Ioo 0 a) = volume.restrict (Ioc 0 a) := by
    apply Measure.restrict_congr_set
    have h : ∀ᵐ t : ℝ ∂volume,t≠a := by simp [ae_iff,measure_singleton]
    filter_upwards [h] with t ht
    simp [lt_iff_le_and_ne,ht,Ne.symm ht]
  have hR2 : volume.restrict (Ici a) = volume.restrict (Ioi a) := by
    apply Measure.restrict_congr_set
    have h : ∀ᵐ t : ℝ ∂volume,t≠a := by simp [ae_iff,measure_singleton]
    filter_upwards [h] with t ht
    simp [lt_iff_le_and_ne,ht,Ne.symm ht]
  rw [hR1,hR2]
  change (∫⁻ t in Ioc 0 a,F t)+(∫⁻ t in Ioi a,G t)=_
  simp only [F,G,ENNReal.ofReal_mul (show 0≤A*w*a by positivity),
    ENNReal.ofReal_mul (show 0≤B*w*a^2 by positivity)]
  rw [lintegral_const_mul _ (by fun_prop),lintegral_const_mul _ (by fun_prop),
    positive_rpow_interval (by linarith : -1<p-2) ha,
    positive_rpow_tail (by linarith : p-3< -1) ha']
  have hpa : 0<p-2+1 := by linarith
  have hpb : p-3+1<0 := by linarith
  have hX : 0≤A*w*a*(a^(p-2+1)/(p-2+1)) := by positivity
  have hY : 0≤B*w*a^2*(-a^(p-3+1)/(p-3+1)) := by
    rw [show p-3+1=-(2-p) by ring,div_neg,neg_div,neg_neg]
    have hh : 0<2-p := by linarith
    positivity
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_add hX hY]
  congr 1
  have h1 : a*a^(p-2+1)=a^p := by
    nth_rw 1 [←Real.rpow_one a]
    rw [←Real.rpow_add ha']; congr 1; ring
  have h2 : a^2*a^(p-3+1)=a^p := by
    rw [←Real.rpow_natCast a 2,←Real.rpow_add ha']; congr 1; norm_num; ring
  calc
    _ = A*w*(a*a^(p-2+1))/(p-2+1) - B*w*(a^2*a^(p-3+1))/(p-3+1) := by ring
    _ = _ := by rw [h1,h2,show p-2+1=p-1 by ring,show p-3+1=-(2-p) by ring,div_neg,sub_neg_eq_add]; ring

/-- Strong weighted interpolation for every strict interior p. The endpoint
bounds are true moment integrals, not abstract assumptions of the desired
interpolation property. -/
theorem finite_weighted_interpolation (μ : Measure α) [IsFiniteMeasure μ]
    (T : (ι→ℂ) →ₗ[ℂ] (α→ℂ)) (w : ι→ℝ)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B) (hw : ∀ i,0≤w i)
    (hInt1 : ∀ c,Integrable (fun x=>‖T c x‖) μ)
    (hInt2 : ∀ c,Integrable (fun x=>‖T c x‖^2) μ)
    (h1 : ∀ c,(∫x,‖T c x‖ ∂μ) ≤ A*∑i,w i*‖c i‖)
    (h2 : ∀ c,(∫x,‖T c x‖^2 ∂μ) ≤ B*∑i,w i*‖c i‖^2)
    {p : ℝ} (hp : 1<p) (hp2 : p<2) (c : ι→ℂ) :
    (∫⁻x,ENNReal.ofReal (‖T c x‖^p) ∂μ) ≤
      ENNReal.ofReal (2^p*p*(A/(p-1)+B/(2-p))*∑i,w i*‖c i‖^p) := by
  let f : α→ℝ := fun x=>‖T c x‖/2
  let g : ℝ→ℝ := fun t=>t^(p-1)
  have hfn : 0≤ᵐ[μ] f := ae_of_all _ fun x=>by unfold f; positivity
  have hfm : AEMeasurable f μ := (hInt1 c).aemeasurable.div_const _
  have hgi : ∀ t>0,IntervalIntegrable g volume 0 t := fun t ht=>
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hgn : ∀ᵐ t ∂volume.restrict (Ioi 0),0≤g t :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht=>Real.rpow_nonneg ht.le _)
  have hL := lintegral_comp_eq_lintegral_meas_lt_mul μ hfn hfm hgi hgn
  have hPrimitive : ∀ x,(∫ t in 0..f x,g t) = ‖T c x‖^p/(2^p*p) := by
    intro x
    unfold f g
    rw [integral_rpow (Or.inl (by linarith : -1<p-1)),show p-1+1=p by ring,
        Real.zero_rpow (by linarith : p≠0),sub_zero,
        Real.div_rpow (norm_nonneg _) (by norm_num)]
    ring
  simp_rw [hPrimitive] at hL
  let C := (A/(p-1)+B/(2-p))
  have hC : 0≤C := by unfold C; positivity
  let H (i:ι) (t:ℝ) := ENNReal.ofReal
      (if t<‖c i‖ then A*w i*‖c i‖*t^(p-2) else B*w i*‖c i‖^2*t^(p-3))
  have hHm : ∀ i,Measurable (H i) := by
    intro i
    unfold H
    exact Measurable.ennreal_ofReal
      (Measurable.piecewise measurableSet_Iio (by fun_prop) (by fun_prop))
  have hTail : (∫⁻t in Ioi 0, μ {x|t<f x}*ENNReal.ofReal (g t)) ≤
      ∫⁻t in Ioi 0, ∑i,H i t := by
    apply lintegral_mono_ae
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    change 0<t at ht
    have h := synthesis_tail μ T w A B hA hB hw hInt1 hInt2 h1 h2 c ht
    have ht' : 0≤g t := Real.rpow_nonneg ht.le _
    have hm : μ {x|t<f x} = ENNReal.ofReal (μ.real {x|t<f x}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hm,←ENNReal.ofReal_mul (show 0≤μ.real {x|t<f x} from ENNReal.toReal_nonneg)]
    apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h ht')).trans
    rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_le_sum
      intro i _
      unfold H g
      apply ENNReal.ofReal_le_ofReal
      split
      · rw [div_eq_mul_inv,mul_assoc,←Real.rpow_neg_one,←Real.rpow_add ht]
        ring_nf <;> exact le_rfl
      · rw [div_eq_mul_inv,mul_assoc,
            ←Real.rpow_natCast t 2,←Real.rpow_neg ht.le,←Real.rpow_add ht]
        ring_nf <;> exact le_rfl
    · intro i _
      split <;> positivity [hw i]
  rw [lintegral_finsetSum _ (fun i _=>hHm i)] at hTail
  have hEach : ∀ i,(∫⁻t in Ioi 0,H i t)=ENNReal.ofReal (C*w i*‖c i‖^p) :=
    fun i=>weighted_tail_integral hp hp2 (norm_nonneg _) hA hB (hw i)
  simp_rw [hEach] at hTail
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>by positivity [hw i])] at hTail
  have he : (∑ i,C*w i*‖c i‖^p) = C*∑i,w i*‖c i‖^p := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
  rw [he] at hTail
  have hBound := hL.le.trans hTail
  let K := (2:ℝ)^p*p
  have hK : 0<K := by unfold K; positivity
  have hEq : (fun x=>ENNReal.ofReal (‖T c x‖^p/(2^p*p))) =
      fun x=>ENNReal.ofReal K⁻¹ * ENNReal.ofReal (‖T c x‖^p) := by
    funext x
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold K
    ring
  rw [hEq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hBound
  -- Multiply by the positive finite scale to recover the original moment.
  have hh : ENNReal.ofReal K*(ENNReal.ofReal K⁻¹ * ∫⁻x,ENNReal.ofReal (‖T c x‖^p) ∂μ) ≤
      ENNReal.ofReal K*ENNReal.ofReal (C*∑i,w i*‖c i‖^p) := by gcongr
  rw [←mul_assoc,←ENNReal.ofReal_mul hK.le,mul_inv_cancel₀ hK.ne',
      ENNReal.ofReal_one,one_mul,←ENNReal.ofReal_mul hK.le] at hh
  simpa [K,C,mul_assoc] using hh

end
end R466.CD
