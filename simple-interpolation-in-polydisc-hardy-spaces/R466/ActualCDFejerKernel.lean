module

public import R466.ActualCDModifiedKernelPair
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import R466.ActualCDWeightedInterpolation

@[expose] public section

/- Original exact body: ActualCDEvenConjugate.lean, source SHA256 42c86b171af770cd47255a8e72e9d112a8006911ede37bdd4f03b3cf66477ef1. -/

/-! Actual even-integer conjugate-function bound. An elementary compact
unit-circle inequality plus the polynomial constant-coefficient mean yields
the bound without assuming the external M. Riesz theorem. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate

def evenReal (m:ℕ) (z:ℂ) : ℝ := (-1:ℝ)^m*(z^(2*m)).re

lemma evenReal_imaginary (m:ℕ) {z:ℂ} (hz:‖z‖=1) (hr:z.re=0) :
    evenReal m z=1 := by
  have hi : z.im^2=1 := by
    have h:=Complex.sq_norm z
    rw [hz,Complex.normSq_apply,hr] at h
    nlinarith
  have he : z^2=(-1:ℂ) := by
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hr] <;> nlinarith
  unfold evenReal
  rw [pow_mul,he]
  simp only [←Complex.ofReal_neg,←Complex.ofReal_one,←Complex.ofReal_pow,Complex.ofReal_re]
  rw [←mul_pow]
  norm_num

lemma evenReal_unit_bound (m:ℕ) {z:ℂ} (hz:‖z‖=1) :
    -1≤evenReal m z := by
  have h := Complex.abs_re_le_norm (z^(2*m))
  rw [norm_pow,hz,one_pow] at h
  have hh : |evenReal m z|≤1 := by
    unfold evenReal
    rw [abs_mul,abs_pow]
    simpa using h
  exact (abs_le.mp hh).1

/-- Pure algebraic compactness: when a unit complex number is close to the
imaginary axis the signed real part of its even power is positive. -/
theorem even_conjugate_pointwise (m:ℕ) (hm:0<m) :
    ∃C:ℝ,0<C ∧ ∀z:ℂ,‖z‖^(2*m)≤2*evenReal m z+C*|z.re|^(2*m) := by
  let K : Set ℂ := Metric.sphere 0 1 ∩ {z|evenReal m z≤1/2}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_le (by unfold evenReal; fun_prop) continuous_const)
  have hPos : ∀z∈K,0 < |z.re|^(2*m) := by
    intro z hz
    have hNorm : ‖z‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hz.1
    have hr : z.re≠0 := by
      intro he
      have HH:=evenReal_imaginary m hNorm he
      have hh : evenReal m z≤1/2:=hz.2
      linarith
    exact pow_pos (abs_pos.mpr hr) _
  have hC : ∃C:ℝ,0<C ∧ ∀z:ℂ,‖z‖=1→1≤2*evenReal m z+C*|z.re|^(2*m) := by
    by_cases hne : K.Nonempty
    · obtain ⟨z0,hz0,hmin⟩:=hK.exists_isMinOn hne
        (show ContinuousOn (fun z:ℂ=>|z.re|^(2*m)) K by fun_prop)
      let δ:=|z0.re|^(2*m)
      have hδ:0<δ:=hPos z0 hz0
      refine ⟨3/δ,by positivity,?_⟩
      intro z hz
      by_cases hh:evenReal m z≤1/2
      · have hmem:z∈K:=⟨by simpa [Metric.mem_sphere,dist_zero_right] using hz,hh⟩
        have hmin' : δ≤ |z.re|^(2*m) := hmin hmem
        have hmul:3≤3/δ*|z.re|^(2*m) := by
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ hδ).mpr (by linarith)
        linarith [evenReal_unit_bound m hz]
      · have hnon : 0≤3/δ*|z.re|^(2*m) := by positivity
        linarith
    · refine ⟨1,zero_lt_one,fun z hz=>?_⟩
      have hh:¬evenReal m z≤1/2 := fun he=>hne ⟨z,⟨by simpa [Metric.mem_sphere,dist_zero_right] using hz,he⟩⟩
      nlinarith [pow_nonneg (abs_nonneg z.re) (2*m)]
  obtain ⟨C,hC,hUnit⟩:=hC
  refine ⟨C,hC,?_⟩
  intro z
  by_cases hz:z=0
  · subst z; simp [evenReal,show 2*m≠0 by omega]
  let w:ℂ:=z/(‖z‖:ℂ)
  have hN:=norm_pos_iff.mpr hz
  have hw : ‖w‖=1 := by simp [w,norm_div,Complex.norm_real,abs_of_pos hN,hN.ne']
  have he : z=(‖z‖:ℂ)*w := by unfold w; field_simp [Complex.ofReal_ne_zero.mpr hN.ne']
  have h := hUnit w hw
  have hE : evenReal m z=‖z‖^(2*m)*evenReal m w := by
    nth_rw 1 [he]
    unfold evenReal
    rw [mul_pow,←Complex.ofReal_pow,Complex.re_ofReal_mul]
    ring
  have hR : |z.re|^(2*m)=‖z‖^(2*m)*|w.re|^(2*m) := by
    nth_rw 1 [he]
    rw [Complex.re_ofReal_mul,abs_mul,abs_of_pos hN,mul_pow]
  rw [hE,hR]
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg hN.le (2*m))]

def polyBoundary (P : Polynomial ℂ) (θ : CAngle) : ℂ := P.eval (circPhase θ)

lemma polyBoundary_cont (P : Polynomial ℂ) : Continuous (polyBoundary P) :=
  P.continuous.comp circPhase_cont

lemma polyBoundary_mean (P : Polynomial ℂ) :
    (∫θ,polyBoundary P θ ∂cHaar)=P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have he:(fun θ=>polyBoundary (P+Q) θ)=fun θ=>polyBoundary P θ+polyBoundary Q θ:=by
      funext θ;simp [polyBoundary]
    rw [he,Polynomial.eval_add,integral_add
      ((polyBoundary_cont P).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((polyBoundary_cont Q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),hP,hQ]
  | monomial n c =>
    simp only [polyBoundary,Polynomial.eval_monomial]
    rw [integral_const_mul]
    have h:=circPhase_pair n 0
    simp only [pow_zero,map_one,mul_one] at h
    rw [h]
    by_cases hn:n=0
    · subst n; simp
    · simp [hn]

lemma polyBoundary_even_mean (P : Polynomial ℂ) (m:ℕ) :
    (∫θ,evenReal m (polyBoundary P θ) ∂cHaar)=evenReal m (P.eval 0) := by
  unfold evenReal
  have hi:=((polyBoundary_cont P).pow (2*m)).integrable_of_hasCompactSupport
    (μ:=cHaar) (HasCompactSupport.of_compactSpace _)
  have he:(∫θ,(polyBoundary P θ^(2*m)).re ∂cHaar)=
    (∫θ,polyBoundary P θ^(2*m) ∂cHaar).re := integral_re hi
  rw [integral_const_mul,he]
  have hF:(fun θ=>polyBoundary P θ^(2*m))=polyBoundary (P^(2*m)):=by funext θ; simp [polyBoundary]
  rw [hF,polyBoundary_mean]
  simp

lemma polyBoundary_real_mean (P:Polynomial ℂ) :
    (∫θ,(polyBoundary P θ).re ∂cHaar)=(P.eval 0).re := by
  calc
    _=(∫θ,polyBoundary P θ ∂cHaar).re:=integral_re ((polyBoundary_cont P).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _=_:=by rw [polyBoundary_mean]

theorem actual_even_conjugate_bound (m:ℕ) (hm:0<m) :
    ∃C:ℝ,0<C ∧ ∀P:Polynomial ℂ,(P.eval 0).im=0→
      (∫θ,‖polyBoundary P θ‖^(2*m) ∂cHaar) ≤
        C*(∫θ,|(polyBoundary P θ).re|^(2*m) ∂cHaar) := by
  obtain ⟨C,hC,hpoint⟩:=even_conjugate_pointwise m hm
  refine ⟨2+C,by linarith,?_⟩
  intro P hP
  have hCont := polyBoundary_cont P
  have hInt1 : Integrable (fun θ=>‖polyBoundary P θ‖^(2*m)) cHaar :=
    (hCont.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt2 : Integrable (fun θ=>|(polyBoundary P θ).re|^(2*m)) cHaar :=
    ((continuous_re.comp hCont).abs.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntR : Integrable (fun θ=>|(polyBoundary P θ).re|) cHaar :=
    ((continuous_re.comp hCont).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmA : |(P.eval 0).re|≤ ∫θ,|(polyBoundary P θ).re| ∂cHaar := by
    rw [←polyBoundary_real_mean]
    exact abs_integral_le_integral_abs
  have hJ := (convexOn_pow (2*m)).map_integral_le (by fun_prop : ContinuousOn (fun x:ℝ=>x^(2*m)) (Ici 0))
      isClosed_Ici (ae_of_all _ fun θ => Set.mem_Ici.mpr (abs_nonneg ((polyBoundary P θ).re))) hIntR hInt2
  have hMean : |(P.eval 0).re|^(2*m)≤∫θ,|(polyBoundary P θ).re|^(2*m) ∂cHaar :=
    (pow_le_pow_left₀ (abs_nonneg _) hmA _).trans hJ
  have hEval : evenReal m (P.eval 0)≤ |(P.eval 0).re|^(2*m) := by
    have he : P.eval 0=((P.eval 0).re:ℂ) := by apply Complex.ext <;> simp [hP]
    nth_rw 1 [he]
    unfold evenReal
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
    exact (le_abs_self _).trans (by rw [abs_mul,abs_pow,abs_of_nonpos (by norm_num : (-1:ℝ)≤0),neg_neg,one_pow,one_mul,abs_pow])
  have hIntE : Integrable (fun θ=>evenReal m (polyBoundary P θ)) cHaar :=
    (show Continuous (fun θ=>evenReal m (polyBoundary P θ)) by unfold evenReal; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫θ,(2*evenReal m (polyBoundary P θ)+C*|(polyBoundary P θ).re|^(2*m)) ∂cHaar :=
      integral_mono hInt1 ((hIntE.const_mul _).add (hInt2.const_mul _)) (fun θ=>hpoint _)
    _ = 2*evenReal m (P.eval 0)+C*(∫θ,|(polyBoundary P θ).re|^(2*m) ∂cHaar) := by
      rw [integral_add (hIntE.const_mul _) (hInt2.const_mul _),integral_const_mul,integral_const_mul,polyBoundary_even_mean]
    _ ≤ _ := by linarith [hEval.trans hMean]

end
end R466.CD

/- Original exact body: ActualCDProjectionInterpolation.lean, source SHA256 43ae41a7cbfc0b372fd91e838ddfabd4f80ce217c0c66a2ace87c77b41aafdeb. -/

/-! Distribution-function interpolation for actual bounded measurable Fourier
inputs. Unlike a mere finite coefficient interpolation, the two truncations
are the genuine large/small value sets of an arbitrary measurable function.
The intended linear operator is a finite Fejér Fourier projection, so no
existence of a Hardy-space projection is used. -/
namespace R466.CD
noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def BoundedInput (f:X→ℂ) : Prop := Measurable f ∧ ∃C:ℝ,∀x,‖f x‖≤C

def inputLarge (f:X→ℂ) (t:ℝ) : X→ℂ := fun x=>if t<‖f x‖ then f x else 0

def inputSmall (f:X→ℂ) (t:ℝ) : X→ℂ := fun x=>if t<‖f x‖ then 0 else f x

lemma input_split (f:X→ℂ) (t:ℝ) : inputLarge f t+inputSmall f t=f := by
  funext x
  simp only [Pi.add_apply,inputLarge,inputSmall]
  split <;> simp

lemma inputLarge_bounded {f:X→ℂ} (hf:BoundedInput f) (t:ℝ) :
    BoundedInput (inputLarge f t) := by
  obtain ⟨hM,C,hC⟩:=hf
  refine ⟨Measurable.piecewise (measurableSet_lt measurable_const hM.norm) hM measurable_const,
    max C 0,?_⟩
  intro x
  unfold inputLarge
  split
  · exact (hC x).trans (le_max_left _ _)
  · simpa using le_max_right C 0

lemma inputSmall_bounded {f:X→ℂ} (hf:BoundedInput f) (t:ℝ) :
    BoundedInput (inputSmall f t) := by
  obtain ⟨hM,C,hC⟩:=hf
  refine ⟨Measurable.piecewise (measurableSet_lt measurable_const hM.norm) measurable_const hM,
    max C 0,?_⟩
  intro x
  unfold inputSmall
  split
  · simpa using le_max_right C 0
  · exact (hC x).trans (le_max_left _ _)

lemma boundedInput_moment {μ:Measure X} [IsFiniteMeasure μ] {f:X→ℂ}
    (hf:BoundedInput f) {a:ℝ} (ha:0≤a) :
    Integrable (fun x=>‖f x‖^a) μ := by
  obtain ⟨hm,C,hC⟩:=hf
  apply Integrable.of_bound ((hm.norm.pow_const _).aestronglyMeasurable) ((max C 0)^a)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((hC x).trans (le_max_left _ _)) ha

lemma projection_tail (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsFiniteMeasure ν]
    (T:(X→ℂ)→Y→ℂ)
    (hAdd:∀ f g,BoundedInput f→BoundedInput g→T (f+g)=T f+T g)
    (hOut:∀f,BoundedInput f→BoundedInput (T f))
    {a b A B:ℝ} (ha:0<a) (hb:0<b) (hA:0≤A) (hB:0≤B)
    (h1:∀f,BoundedInput f→(∫ y,‖T f y‖^a ∂ν)≤A*(∫x,‖f x‖^a ∂μ))
    (h2:∀f,BoundedInput f→(∫ y,‖T f y‖^b ∂ν)≤B*(∫x,‖f x‖^b ∂μ))
    {f:X→ℂ} (hf:BoundedInput f) {t:ℝ} (ht:0<t) :
    ν.real {y|t<‖T f y‖/2} ≤
      ∫x, (if t<‖f x‖ then A*‖f x‖^a/t^a else B*‖f x‖^b/t^b) ∂μ := by
  let l:=inputLarge f t
  let s:=inputSmall f t
  have hl:=inputLarge_bounded hf t
  have hs:=inputSmall_bounded hf t
  have hSplit : T f=T l+T s := by
    rw [←input_split f t]
    exact hAdd _ _ hl hs
  let L:Set Y:={y|t^a≤‖T l y‖^a}
  let S:Set Y:={y|t^b≤‖T s y‖^b}
  have hIncl:{y|t<‖T f y‖/2}⊆L∪S := by
    intro y hy
    by_contra hn
    have hL:‖T l y‖<t:=by
      by_contra h
      exact hn (Or.inl (Real.rpow_le_rpow ht.le (le_of_not_gt h) ha.le))
    have hS:‖T s y‖<t:=by
      by_contra h
      exact hn (Or.inr (Real.rpow_le_rpow ht.le (le_of_not_gt h) hb.le))
    change t<‖T f y‖/2 at hy
    rw [hSplit,Pi.add_apply] at hy
    linarith [norm_add_le (T l y) (T s y)]
  have hL : ν.real L ≤ A*(∫x,‖l x‖^a ∂μ)/t^a := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
    calc
      _ = t^a*ν.real L := mul_comm _ _
      _ ≤ ∫y,‖T l y‖^a ∂ν := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun y=>Real.rpow_nonneg (norm_nonneg _) _) (boundedInput_moment (hOut _ hl) ha.le) _
      _ ≤ _ := h1 _ hl
  have hS : ν.real S ≤ B*(∫x,‖s x‖^b ∂μ)/t^b := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
    calc
      _ = t^b*ν.real S := mul_comm _ _
      _ ≤ ∫y,‖T s y‖^b ∂ν := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun y=>Real.rpow_nonneg (norm_nonneg _) _) (boundedInput_moment (hOut _ hs) hb.le) _
      _ ≤ _ := h2 _ hs
  calc
    _ ≤ ν.real (L∪S) := measureReal_mono hIncl
    _ ≤ ν.real L+ν.real S := measureReal_union_le _ _
    _ ≤ _ := add_le_add hL hS
    _ = _ := by
      simp only [div_eq_mul_inv,←integral_const_mul,←integral_mul_const]
      rw [←integral_add (((boundedInput_moment hl ha.le).const_mul A).mul_const _)
        (((boundedInput_moment hs hb.le).const_mul B).mul_const _)]
      apply integral_congr_ae
      filter_upwards with x
      unfold inputLarge inputSmall
      split <;> simp [Real.zero_rpow ha.ne',Real.zero_rpow hb.ne',div_eq_mul_inv]

/-- General truncated power integral with arbitrary real endpoint powers. -/
lemma projection_tail_primitive {a b p v A B:ℝ}
    (ha:0<a) (hap:a<p) (hpb:p<b) (hv:0≤v) (hA:0≤A) (hB:0≤B) :
    (∫⁻ t in Ioi 0,ENNReal.ofReal (if t<v then A*v^a*t^(p-1-a) else B*v^b*t^(p-1-b))) =
      ENNReal.ofReal ((A/(p-a)+B/(b-p))*v^p) := by
  by_cases hz:v=0
  · subst v
    simp [Real.zero_rpow ha.ne',Real.zero_rpow (show b≠0 by linarith),Real.zero_rpow (show p≠0 by linarith)]
  have hv':0<v:=lt_of_le_of_ne hv (Ne.symm hz)
  let F:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal (A*v^a*t^(p-1-a))
  let G:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal (B*v^b*t^(p-1-b))
  have hF:Measurable F:=by unfold F; fun_prop
  have hG:Measurable G:=by unfold G; fun_prop
  have he:(fun t:ℝ=>ENNReal.ofReal (if t<v then A*v^a*t^(p-1-a) else B*v^b*t^(p-1-b))) =
      (Iio v).indicator F+(Ici v).indicator G := by
    funext t
    by_cases ht:t<v
    · simp [Pi.add_apply,Set.indicator,F,G,ht,not_le_of_gt ht]
    · simp [Pi.add_apply,Set.indicator,F,G,ht,le_of_not_gt ht]
  rw [he]
  change (∫⁻ t in Ioi 0,(Iio v).indicator F t+(Ici v).indicator G t)=_
  rw [lintegral_add_left (hF.indicator measurableSet_Iio),lintegral_indicator measurableSet_Iio,
    lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Ici]
  have hI:Iio v∩Ioi 0=Ioo 0 v:=by ext t; simp [and_comm]
  have hJ:Ici v∩Ioi 0=Ici v:=inter_eq_left.mpr (fun t ht=>hv'.trans_le ht)
  rw [hI,hJ]
  have hR1:volume.restrict (Ioo 0 v)=volume.restrict (Ioc 0 v):=by
    apply Measure.restrict_congr_set
    have h:∀ᵐ t:ℝ∂volume,t≠v:=by simp [ae_iff,measure_singleton]
    filter_upwards [h] with t ht
    simp [lt_iff_le_and_ne,ht,Ne.symm ht]
  have hR2:volume.restrict (Ici v)=volume.restrict (Ioi v):=by
    apply Measure.restrict_congr_set
    have h:∀ᵐ t:ℝ∂volume,t≠v:=by simp [ae_iff,measure_singleton]
    filter_upwards [h] with t ht
    simp [lt_iff_le_and_ne,ht,Ne.symm ht]
  rw [hR1,hR2]
  change (∫⁻t in Ioc 0 v,F t)+(∫⁻t in Ioi v,G t)=_
  simp only [F,G,ENNReal.ofReal_mul (show 0≤A*v^a by positivity),
    ENNReal.ofReal_mul (show 0≤B*v^b by positivity)]
  rw [lintegral_const_mul _ (by fun_prop),lintegral_const_mul _ (by fun_prop),
    positive_rpow_interval (by linarith:-1<p-1-a) hv,
    positive_rpow_tail (by linarith:p-1-b < -1) hv']
  have hA':0<p-1-a+1:=by linarith
  have hB':0<b-p:=by linarith
  rw [show p-1-b+1=-(b-p) by ring,div_neg,neg_div,neg_neg,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have he1:v^a*v^(p-1-a+1)=v^p:=by rw [←Real.rpow_add hv']; congr 1; ring
  have he2:v^b*v^(-(b-p))=v^p:=by rw [←Real.rpow_add hv']; congr 1; ring
  calc
    _=A*(v^a*v^(p-1-a+1))/(p-1-a+1)+B*(v^b*v^(-(b-p)))/(b-p):=by ring
    _=_:=by rw [he1,he2,show p-1-a+1=p-a by ring]; ring

/-- Actual strong moment interpolation of bounded measurable inputs. This
does not postulate a bounded Hardy projection: its endpoints are concrete
integral inequalities on an explicitly given operator and its pointwise sum. -/
theorem bounded_input_interpolation (μ:Measure X) [IsFiniteMeasure μ]
    (ν:Measure Y) [IsFiniteMeasure ν] (T:(X→ℂ)→Y→ℂ)
    (hAdd:∀f g,BoundedInput f→BoundedInput g→T (f+g)=T f+T g)
    (hOut:∀f,BoundedInput f→BoundedInput (T f))
    {a b A B p:ℝ} (ha:0<a) (hap:a<p) (hpb:p<b) (hA:0≤A) (hB:0≤B)
    (h1:∀f,BoundedInput f→(∫y,‖T f y‖^a ∂ν)≤A*(∫x,‖f x‖^a ∂μ))
    (h2:∀f,BoundedInput f→(∫y,‖T f y‖^b ∂ν)≤B*(∫x,‖f x‖^b ∂μ))
    {f:X→ℂ} (hf:BoundedInput f) :
    (∫⁻y,ENNReal.ofReal (‖T f y‖^p) ∂ν) ≤
      ENNReal.ofReal (2^p*p*(A/(p-a)+B/(b-p))) *
        ∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ := by
  have hp:0<p:=ha.trans hap
  let g:ℝ→ℝ:=fun t=>t^(p-1)
  let v:Y→ℝ:=fun y=>‖T f y‖/2
  have hvN:0≤ᵐ[ν] v:=ae_of_all _ fun y=>by unfold v; positivity
  have hvM:AEMeasurable v ν:=(hOut _ hf).1.norm.aemeasurable.div_const _
  have hgi:∀t>0,IntervalIntegrable g volume 0 t:=fun t ht=>
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hgn:∀ᵐt∂volume.restrict (Ioi 0),0≤g t:=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht=>Real.rpow_nonneg ht.le _)
  have hL:=lintegral_comp_eq_lintegral_meas_lt_mul ν hvN hvM hgi hgn
  have hPrimitive:∀y,(∫t in 0..v y,g t)=‖T f y‖^p/(2^p*p):=by
    intro y
    unfold v g
    rw [integral_rpow (Or.inl (by linarith:-1<p-1)),show p-1+1=p by ring,
      Real.zero_rpow hp.ne',sub_zero,Real.div_rpow (norm_nonneg _) (by norm_num)]
    ring
  simp_rw [hPrimitive] at hL
  let H:ℝ→X→ℝ≥0∞:=fun t x=>ENNReal.ofReal
    (if t<‖f x‖ then A*‖f x‖^a*t^(p-1-a) else B*‖f x‖^b*t^(p-1-b))
  have hH:Measurable (Function.uncurry H):=by
    unfold H Function.uncurry
    have hfm:Measurable (fun w:ℝ×X=>‖f w.2‖):=hf.1.norm.comp measurable_snd
    exact Measurable.ennreal_ofReal (Measurable.piecewise (measurableSet_lt measurable_fst hfm)
      (by fun_prop) (by fun_prop))
  have hTail:(∫⁻t in Ioi 0,ν {y|t<v y}*ENNReal.ofReal (g t)) ≤
      ∫⁻t in Ioi 0,∫⁻x,H t x ∂μ:=by
    apply lintegral_mono_ae
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    change 0<t at ht
    have h:=projection_tail μ ν T hAdd hOut ha (ha.trans (hap.trans hpb)) hA hB h1 h2 hf ht
    let K:X→ℝ:=fun x=>if t<‖f x‖ then A*‖f x‖^a/t^a else B*‖f x‖^b/t^b
    have hKI:Integrable K μ:=by
      have hA' := ((boundedInput_moment (μ:=μ) hf ha.le).const_mul A).div_const (t^a)
      have hB' := ((boundedInput_moment (μ:=μ) hf (ha.trans (hap.trans hpb)).le).const_mul B).div_const (t^b)
      exact Integrable.piecewise (measurableSet_lt measurable_const hf.1.norm).nullMeasurableSet hA'.integrableOn hB'.integrableOn
    have hKg:Integrable (fun x=>g t*K x) μ:=hKI.const_mul _
    have hKN:∀x,0≤g t*K x:=by
      intro x; unfold g K; split <;> positivity
    have hν:ν {y|t<v y}=ENNReal.ofReal (ν.real {y|t<v y}):=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hν,←ENNReal.ofReal_mul (show 0≤ν.real {y|t<v y} from ENNReal.toReal_nonneg)]
    apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.le _))).trans
    rw [mul_comm,←integral_const_mul,ofReal_integral_eq_lintegral_ofReal hKg (ae_of_all _ hKN)]
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    unfold g K
    split
    · rw [div_eq_mul_inv,←Real.rpow_neg ht.le]
      rw [mul_comm (t^(p-1)) _,mul_assoc,←Real.rpow_add ht]
      ring_nf; exact le_rfl
    · rw [div_eq_mul_inv,←Real.rpow_neg ht.le]
      rw [mul_comm (t^(p-1)) _,mul_assoc,←Real.rpow_add ht]
      ring_nf; exact le_rfl
  rw [lintegral_lintegral_swap hH.aemeasurable] at hTail
  simp_rw [H,projection_tail_primitive ha hap hpb (norm_nonneg _) hA hB] at hTail
  let C:=A/(p-a)+B/(b-p)
  have hC:0≤C:=by unfold C; positivity
  change _ ≤ ∫⁻ x,ENNReal.ofReal (C*‖f x‖^p) ∂μ at hTail
  simp_rw [ENNReal.ofReal_mul hC] at hTail
  rw [lintegral_const_mul _ ((hf.1.norm.pow_const _).ennreal_ofReal)] at hTail
  have hBound:=hL.le.trans hTail
  let J:ℝ:=2^p*p
  have hJ:0<J:=by unfold J; positivity
  have hEq:(fun y=>ENNReal.ofReal (‖T f y‖^p/(2^p*p)))=
      fun y=>ENNReal.ofReal J⁻¹*ENNReal.ofReal (‖T f y‖^p):=by
    funext y
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold J; ring
  rw [hEq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hBound
  have hh:ENNReal.ofReal J*(ENNReal.ofReal J⁻¹*∫⁻y,ENNReal.ofReal (‖T f y‖^p) ∂ν) ≤
      ENNReal.ofReal J*(ENNReal.ofReal C*∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ):=by gcongr
  rw [←mul_assoc,←ENNReal.ofReal_mul hJ.le,mul_inv_cancel₀ hJ.ne',ENNReal.ofReal_one,one_mul,
    ←mul_assoc,←ENNReal.ofReal_mul hJ.le] at hh
  simpa [J,C,mul_assoc] using hh

end
end R466.CD

/- Original exact body: ActualCDFejerKernel.lean, source SHA256 213cb99fe9bbe5d954f5e03c4ab93310d30611052173828daa5abdf1c815bf3b. -/

/-! Explicit positive Fejér kernel and its analytic half. The identity of
its real part with a normalized squared geometric sum is proved before
using any norm estimate or approximation. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def fejerGeo (N:ℕ) (x:CAngle) : ℂ :=
  ∑j∈Finset.range N,circPhase x^j

def fejerAnalyticRaw (N:ℕ) (x:CAngle) : ℂ :=
  (N:ℂ)+2*∑i∈Finset.range N,∑j∈Finset.range i,circPhase x^(i-j)

def fejerAnalytic (N:ℕ) (x:CAngle) : ℂ := fejerAnalyticRaw N x/(N:ℂ)

def fejerReal (N:ℕ) (x:CAngle) : ℝ := ‖fejerGeo N x‖^2/(N:ℝ)

lemma phase_pow_pair_sub {i j:ℕ} (h : j ≤ i) (x:CAngle) :
    circPhase x^i*conj (circPhase x^j)=circPhase x^(i-j) := by
  have hz:circPhase x*conj (circPhase x)=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,circPhase_norm]
    norm_num
  calc
    _=circPhase x^(i-j+j)*conj (circPhase x^j):=by rw [Nat.sub_add_cancel h]
    _=_:=by rw [pow_add,map_pow,mul_assoc,←mul_pow,hz,one_pow,mul_one]

lemma fejerRaw_real (N:ℕ) (x:CAngle) :
    (fejerAnalyticRaw N x).re=‖fejerGeo N x‖^2 := by
  induction N with
  | zero=>simp [fejerAnalyticRaw,fejerGeo]
  | succ N ih=>
    have hG:fejerGeo (N+1) x=fejerGeo N x+circPhase x^N:=by
      simp [fejerGeo,Finset.sum_range_succ]
    have hA:fejerAnalyticRaw (N+1) x=fejerAnalyticRaw N x+1+
        2*∑j∈Finset.range N,circPhase x^(N-j):=by
      unfold fejerAnalyticRaw
      rw [Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
      ring
    have hPair:(circPhase x^N*conj (fejerGeo N x))=
        ∑j∈Finset.range N,circPhase x^(N-j):=by
      unfold fejerGeo
      rw [map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact phase_pow_pair_sub (Nat.le_of_lt (Finset.mem_range.mp hj)) x
    have hPhase : ‖circPhase x^N‖^2=1:=by simp [norm_pow,circPhase_norm]
    have hNorm:‖fejerGeo N x+circPhase x^N‖^2=
      ‖fejerGeo N x‖^2+1+2*(circPhase x^N*conj (fejerGeo N x)).re:=by
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq,hPhase]
      have hRe:(fejerGeo N x*conj (circPhase x^N)).re=(circPhase x^N*conj (fejerGeo N x)).re:=by
        simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
      rw [hRe]
    rw [hA,hG,Complex.add_re,Complex.add_re,ih,←hPair,hNorm,Complex.one_re]
    have he:∀z:ℂ,((2:ℂ)*z).re=2*z.re:=by
      intro z
      rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]
    rw [he]

lemma fejer_real_part (N:ℕ) (x:CAngle) :
    (fejerAnalytic N x).re=fejerReal N x := by
  unfold fejerAnalytic fejerReal
  rw [←Complex.ofReal_natCast,Complex.div_ofReal_re,fejerRaw_real]

lemma fejerReal_nonneg (N:ℕ) (x:CAngle) : 0≤fejerReal N x := by unfold fejerReal; positivity

lemma fejerGeo_cont (N:ℕ) : Continuous (fejerGeo N) := by
  unfold fejerGeo
  exact continuous_finsetSum _ fun j _=>circPhase_cont.pow j

lemma fejerAnalytic_cont (N:ℕ) : Continuous (fejerAnalytic N) := by
  unfold fejerAnalytic fejerAnalyticRaw
  apply Continuous.div_const
  exact continuous_const.add (continuous_const.mul
    (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>circPhase_cont.pow _))

lemma fejerReal_cont (N:ℕ) : Continuous (fejerReal N) := by
  unfold fejerReal
  exact ((fejerGeo_cont N).norm.pow _).div_const _

lemma fejerGeo_sq_integral (N:ℕ) :
    (∫x,‖fejerGeo N x‖^2 ∂cHaar)=(N:ℝ) := by
  have hPair:(fun x=>fejerGeo N x*conj (fejerGeo N x))=
      fun x=>∑i∈Finset.range N,∑j∈Finset.range N,circPhase x^i*conj (circPhase x^j):=by
    funext x
    unfold fejerGeo
    simp_rw [map_sum,Finset.sum_mul,Finset.mul_sum]
  have hInt:∀i j,Integrable (fun x=>circPhase x^i*conj (circPhase x^j)) cHaar:=
    fun i j=>((circPhase_cont.pow i).mul (continuous_conj.comp (circPhase_cont.pow j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hMean:(∫x,fejerGeo N x*conj (fejerGeo N x) ∂cHaar)=(N:ℂ):=by
    rw [hPair,integral_finsetSum]
    · simp_rw [integral_finsetSum _ (fun j _=>hInt _ j),circPhase_pair]
      have he : ∀i∈Finset.range N,(∑j∈Finset.range N,if i=j then (1:ℂ) else 0)=1 := by
        intro i hi; rw [Finset.sum_eq_single i] <;> simp_all [eq_comm]
      rw [Finset.sum_congr rfl he]
      simp
    · intro i hi; exact integrable_finsetSum _ (fun j _=>hInt i j)
  have hh:=congrArg Complex.re hMean
  have hre:(∫x,(fejerGeo N x*conj (fejerGeo N x)).re ∂cHaar)=
      (∫x,fejerGeo N x*conj (fejerGeo N x) ∂cHaar).re :=
    integral_re (((fejerGeo_cont N).mul (continuous_conj.comp (fejerGeo_cont N))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [←hre] at hh
  simpa [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_pow] using hh

lemma fejerReal_mass {N:ℕ} (hN:0<N) :
    (∫x,fejerReal N x ∂cHaar)=1 := by
  unfold fejerReal
  rw [integral_div,fejerGeo_sq_integral,div_self (by exact_mod_cast hN.ne')]

lemma fejerAnalytic_sub (N:ℕ) (x y:CAngle) :
    fejerAnalytic N (x-y)=
      ((N:ℂ)+2*∑i∈Finset.range N,∑j∈Finset.range i,
        circPhase x^(i-j)*conj (circPhase y^(i-j)))/(N:ℂ) := by
  have h: circPhase (x-y)=circPhase x*conj (circPhase y):=by
    unfold circPhase
    simp [sub_eq_add_neg,AddCircle.toCircle_add,AddCircle.toCircle_neg,Circle.coe_mul]
    exact Complex.inv_eq_conj (Circle.norm_coe _)
  simp [fejerAnalytic,fejerAnalyticRaw,h,mul_pow,map_pow]

lemma fejerGeo_mul_sub (N:ℕ) (x:CAngle) :
    fejerGeo N x*(1-circPhase x)=1-circPhase x^N := by
  unfold fejerGeo
  exact geom_sum_mul_neg _ _

lemma fejerReal_away {N:ℕ} (hN:0<N) (x:CAngle) (h:0<‖1-circPhase x‖) :
    fejerReal N x≤4/((N:ℝ)*‖1-circPhase x‖^2) := by
  have he:=congrArg norm (fejerGeo_mul_sub N x)
  rw [norm_mul] at he
  have ht:‖1-circPhase x^N‖≤2:=by
    have hh:=norm_sub_le (1:ℂ) (circPhase x^N)
    simpa [norm_pow,circPhase_norm,show (1:ℝ)+1=2 by norm_num] using hh
  have hN':0<(N:ℝ):=by exact_mod_cast hN
  unfold fejerReal
  rw [div_le_div_iff₀ hN' (mul_pos hN' (sq_pos_of_pos h))]
  have hs := pow_le_pow_left₀ (by positivity : 0≤‖fejerGeo N x‖*‖1-circPhase x‖) (he.trans_le ht) 2
  rw [mul_pow] at hs
  nlinarith [mul_le_mul_of_nonneg_left hs hN'.le]

end
end R466.CD
