module
public import R572.ActualRandomTable
public import R572.ActualCovarianceAlgebra
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem avoidLo_mean {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) (x:Cube n) :
    finiteExpectation (labelWeight D.threshold) (avoidLo D x)=Real.exp (-lowerAvoidExponent D (weight x)) :=
  label_avoidance_mean x (by have h:=R274.hammingWeight_le x;change weight x ≤ n at h;omega)
    D.threshold D.monotone_threshold D.nonnegative_threshold
theorem avoidHi_mean {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) (x:Cube n) :
    finiteExpectation (labelWeight D.threshold) (avoidHi D x)=Real.exp (-upperAvoidExponent D (weight x)) :=
  label_avoidance_mean x (R274.hammingWeight_le x) D.threshold D.monotone_threshold D.nonnegative_threshold

theorem randomTable_mean {n d K:ℕ} {s b:ℝ} {g:Cube n→ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) :
    meanTable (labelWeight D.threshold) (randomTable D)=g := by
  funext x
  let w:=labelWeight (n:=n) D.threshold
  have hw:=labelWeight_probability (n:=n) D.threshold D.monotone_threshold D.nonnegative_threshold
  unfold meanTable
  change finiteExpectation w (fun ω=>randomTable D ω x)=_
  by_cases hx:weight x∈Set.Icc D.l D.u
  · have he:(fun ω=>randomTable D ω x)=fun ω=>1-(1-fillingValue D (weight x))*avoidLo D x ω-fillingValue D (weight x)*avoidHi D x ω :=
      funext fun ω=>randomTable_inside D ω hx
    rw [he,finiteExpectation_sub,finiteExpectation_sub,finiteExpectation_const hw,finiteExpectation_smul,finiteExpectation_smul]
    change 1-(1-fillingValue D (weight x))*finiteExpectation w (avoidLo D x)-
      fillingValue D (weight x)*finiteExpectation w (avoidHi D x)=_
    rw [show w=labelWeight D.threshold from rfl,avoidLo_mean,avoidHi_mean]
    have hB:= (D.band_iff _ (R274.hammingWeight_le x)).mpr hx
    have hV:layerProfile g (weight x)∈Icc (1/4:ℝ) (3/4) := layerProfile_range hg (R274.hammingWeight_le x) hB
    have hp:=actual_filling_probability hg hs hs1 D hx
    rw [fillingValue_mean D hV (lt_of_lt_of_le (by positivity : 0 < s/16) hp.1),layerProfile_eq hg.invariant]
  · by_cases hbelow:weight x < D.l
    · have ht:(fun ω=>randomTable D ω x)=fun _=>0 := by funext ω;simp [randomTable,hbelow]
      rw [ht,finiteExpectation_const hw]
      have h1:¬ x∈centralBand n s := fun h=>hx ((weight_in_thresholdBand D x).mpr h)
      have h2: centeredWeight x < -centralWidth s := by
        have hL := (D.band_iff D.l (by have:=D.u_lt_n;have:=D.l_le_u;omega)).mpr ⟨le_rfl,D.l_le_u⟩
        change ¬(|centeredWeight x| ≤ centralWidth s) at h1
        change |(D.l:ℝ)-(n:ℝ)/2| ≤ centralWidth s at hL
        have hC:(weight x:ℝ)<D.l := by exact_mod_cast hbelow
        unfold centeredWeight at *
        have hh:= (abs_le.mp hL).2
        by_contra! h'
        exact h1 (abs_le.mpr ⟨h',by linarith⟩)
      exact (hg.below x h2).symm
    · have habove:D.u < weight x := by by_contra! h;exact hx ⟨le_of_not_gt hbelow,h⟩
      have ht:(fun ω=>randomTable D ω x)=fun _=>1 := by funext ω;simp [randomTable,hbelow,habove]
      rw [ht,finiteExpectation_const hw]
      have h1:¬ x∈centralBand n s := fun h=>hx ((weight_in_thresholdBand D x).mpr h)
      have h2:centralWidth s < centeredWeight x := by
        have hU := (D.band_iff D.u D.u_lt_n.le).mpr ⟨D.l_le_u,le_rfl⟩
        change ¬(|centeredWeight x| ≤ centralWidth s) at h1
        change |(D.u:ℝ)-(n:ℝ)/2| ≤ centralWidth s at hU
        have hC:(D.u:ℝ)<weight x := by exact_mod_cast habove
        unfold centeredWeight at *
        have hh:= (abs_le.mp hU).1
        by_contra! h'
        exact h1 (abs_le.mpr ⟨by linarith,h'⟩)
      exact (hg.above x h2).symm

theorem randomFree_mean {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) (x:Cube n) :
    meanTable (labelWeight D.threshold) (fun ω=>freeIndicator (randomFreeSet D ω)) x=
      if x∈centralBand n s then freeProbability D (weight x) else 0 := by
  unfold meanTable
  have he:(fun ω=>freeIndicator (randomFreeSet D ω) x)=
      fun ω=>if weight x∈Set.Icc D.l D.u then avoidLo D x ω-avoidHi D x ω else 0 :=
    funext fun ω=>freeIndicator_random_eq D ω x
  rw [he,←weight_in_thresholdBand D]
  by_cases hx:weight x∈Set.Icc D.l D.u
  · simp only [if_pos hx]
    rw [finiteExpectation_sub,avoidLo_mean,avoidHi_mean];rfl
  · simp only [if_neg hx]
    exact finiteExpectation_const (labelWeight_probability D.threshold D.monotone_threshold D.nonnegative_threshold) 0

theorem covariance_affine2 {Ω:Type*} [Fintype Ω] {w:Ω→ℝ} (hw:probabilityWeight w)
    (a b c d e h:ℝ) (F G U V:Ω→ℝ) :
    covariance w (fun x=>a+b*F x+c*G x) (fun x=>d+e*U x+h*V x)=
      b*e*covariance w F U+b*h*covariance w F V+c*e*covariance w G U+c*h*covariance w G V := by
  simp_rw [covariance_add_left,covariance_add_right,covariance_const_left hw,covariance_const_right hw,
    covariance_smul_left,covariance_smul_right]
  ring

theorem covariance_affine2_bound {Ω:Type*} [Fintype Ω] {w:Ω→ℝ} (hw:probabilityWeight w)
    (a b c d e h:ℝ) (F G U V:Ω→ℝ)
    (hb:|b| ≤ 1) (hc:|c| ≤ 1) (he:|e| ≤ 1) (hh:|h| ≤ 1)
    (Q:ℝ) (hQ:0 ≤ Q)
    (h1:|covariance w F U| ≤ Q) (h2:|covariance w F V| ≤ Q)
    (h3:|covariance w G U| ≤ Q) (h4:|covariance w G V| ≤ Q) :
    |covariance w (fun x=>a+b*F x+c*G x) (fun x=>d+e*U x+h*V x)| ≤ 4*Q := by
  rw [covariance_affine2 hw]
  have hb' : |b*e| ≤ 1 := by rw [abs_mul];have h:=mul_le_mul hb he (abs_nonneg _) zero_le_one;simpa using h
  have hc' : |b*h| ≤ 1 := by rw [abs_mul];have h:=mul_le_mul hb hh (abs_nonneg _) zero_le_one;simpa using h
  have he' : |c*e| ≤ 1 := by rw [abs_mul];have h:=mul_le_mul hc he (abs_nonneg _) zero_le_one;simpa using h
  have hh' : |c*h| ≤ 1 := by rw [abs_mul];have h:=mul_le_mul hc hh (abs_nonneg _) zero_le_one;simpa using h
  have hB1:|b*e*covariance w F U| ≤ Q := by rw [abs_mul];simpa using mul_le_mul hb' h1 (abs_nonneg _) zero_le_one
  have hB2:|b*h*covariance w F V| ≤ Q := by rw [abs_mul];simpa using mul_le_mul hc' h2 (abs_nonneg _) zero_le_one
  have hB3:|c*e*covariance w G U| ≤ Q := by rw [abs_mul];simpa using mul_le_mul he' h3 (abs_nonneg _) zero_le_one
  have hB4:|c*h*covariance w G V| ≤ Q := by rw [abs_mul];simpa using mul_le_mul hh' h4 (abs_nonneg _) zero_le_one
  have H1:=abs_add_le (b*e*covariance w F U) (b*h*covariance w F V)
  have H2:=abs_add_le (b*e*covariance w F U+b*h*covariance w F V) (c*e*covariance w G U)
  have H3:=abs_add_le (b*e*covariance w F U+b*h*covariance w F V+c*e*covariance w G U) (c*h*covariance w G V)
  linarith

def randomOutput {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) (mode:Bool) (ω:LabelSample n) (x:Cube n) : ℝ :=
  if mode then freeIndicator (randomFreeSet D ω) x else randomTable D ω x

theorem randomOutput_affine2 {n d K:ℕ} {s b:ℝ} {g:Cube n→ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) (mode:Bool) {x:Cube n} (hx:weight x∈Set.Icc D.l D.u) :
    ∃ a b c:ℝ,|b| ≤ 1 ∧ |c| ≤ 1 ∧ (∀ ω,randomOutput D mode ω x=a+b*avoidLo D x ω+c*avoidHi D x ω) := by
  cases mode
  · obtain ⟨_,_,h1,h2,_⟩:=actual_filling_probability hg hs hs1 D hx
    have hε:=fillingMargin_pos
    refine ⟨1,-(1-fillingValue D (weight x)),-fillingValue D (weight x),?_,?_,?_⟩
    · apply abs_le.mpr;constructor <;> linarith
    · apply abs_le.mpr;constructor <;> linarith
    · intro ω;rw [randomOutput,if_neg (by decide : ¬false=true),randomTable_inside D ω hx];ring
  · refine ⟨0,1,-1,by norm_num,by norm_num,?_⟩
    intro ω;rw [randomOutput,if_pos rfl,freeIndicator_random_eq,if_pos hx];ring

theorem randomOutput_outside_constant {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) (mode:Bool)
    {x:Cube n} (hx:weight x∉Set.Icc D.l D.u) : ∃ a:ℝ,∀ ω, randomOutput D mode ω x=a := by
  cases mode
  · by_cases h:weight x < D.l
    · exact ⟨0,fun ω=>by simp [randomOutput,randomTable,h]⟩
    · have hu:D.u < weight x := by by_contra! H;exact hx ⟨le_of_not_gt h,H⟩
      exact ⟨1,fun ω=>by simp [randomOutput,randomTable,h,hu]⟩
  · exact ⟨0,fun ω=>by rw [randomOutput,if_pos rfl,freeIndicator_random_eq,if_neg hx]⟩

theorem randomOutput_range {n d K:ℕ} {s b:ℝ} {g:Cube n→ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) (mode:Bool) (ω:LabelSample n) (x:Cube n) :
    randomOutput D mode ω x∈Icc (0:ℝ) 1 := by
  cases mode
  · exact (randomTable_range_free hg hs hs1 D ω x).1
  · unfold randomOutput freeIndicator;simp;split_ifs <;> norm_num

theorem randomOutput_covariance {n d K:ℕ} {s b:ℝ} {g:Cube n→ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) (mode:Bool) (x y:Cube n) :
    |covariance (labelWeight D.threshold) (fun ω=>randomOutput D mode ω x) (fun ω=>randomOutput D mode ω y)| ≤ 
      if x∈centralBand n s ∧ y∈centralBand n s then
        min 1 (28*((positiveSet x∩positiveSet y).card.choose K:ℝ)/(labelMass K (weight y))) else 0 := by
  let w:=labelWeight (n:=n) D.threshold
  have hw:=labelWeight_probability (n:=n) D.threshold D.monotone_threshold D.nonnegative_threshold
  by_cases hxy:x∈centralBand n s ∧ y∈centralBand n s
  · rw [if_pos hxy]
    have hx:weight x∈Set.Icc D.l D.u := (weight_in_thresholdBand D x).mpr hxy.1
    have hy:weight y∈Set.Icc D.l D.u := (weight_in_thresholdBand D y).mpr hxy.2
    have hOne:=covariance_bounded hw (fun ω=>randomOutput_range hg hs hs1 D mode ω x) (fun ω=>randomOutput_range hg hs hs1 D mode ω y)
    apply le_min hOne
    let Q:=((positiveSet x∩positiveSet y).card.choose K:ℝ)*D.threshold (weight y)
    have hQ:0 ≤ Q := mul_nonneg (by positivity) (D.nonnegative_threshold _)
    obtain ⟨a,b,c,hb,hc,hxA⟩:=randomOutput_affine2 hg hs hs1 D mode hx
    obtain ⟨d,e,h,he,hh,hyA⟩:=randomOutput_affine2 hg hs hs1 D mode hy
    have hCov (i j:ℕ) (hj:j ≤ weight y) :
        |covariance w (avoidance (avoidanceSet K x i)) (avoidance (avoidanceSet K y j))| ≤ Q := by
      obtain ⟨h1,h2⟩:=label_avoidance_cov x y (hj.trans (R274.hammingWeight_le y)) D.threshold D.monotone_threshold D.nonnegative_threshold (a:=i)
      rw [abs_of_nonneg h1]
      exact h2.trans (mul_le_mul_of_nonneg_left (D.monotone_threshold hj) (by positivity))
    rw [funext hxA,funext hyA]
    have hF:=covariance_affine2_bound hw a b c d e h (avoidLo D x) (avoidHi D x) (avoidLo D y) (avoidHi D y)
        hb hc he hh Q hQ (hCov _ _ (Nat.sub_le _ _)) (hCov _ _ le_rfl)
        (hCov _ _ (Nat.sub_le _ _)) (hCov _ _ le_rfl)
    have hU:upperAvoidExponent D (weight y) ≤ 7 := (actual_filling_probability hg hs hs1 D hy).2.2.2.2
    have hM:=D.mass_pos _ hy
    have ht:D.threshold (weight y) ≤ 7/labelMass K (weight y) := by
      apply (le_div_iff₀ hM).mpr
      simpa [upperAvoidExponent,mul_comm] using hU
    calc _ ≤ 4*Q := hF
      _ ≤ 4*((positiveSet x∩positiveSet y).card.choose K:ℝ)*(7/labelMass K (weight y)) := by
        unfold Q;rw [←mul_assoc];exact mul_le_mul_of_nonneg_left ht (by positivity)
      _=_ := by ring
  · rw [if_neg hxy]
    by_cases hx:x∈centralBand n s
    · have hy:y∉centralBand n s := fun hy=>hxy ⟨hx,hy⟩
      obtain ⟨a,ha⟩:=randomOutput_outside_constant D mode (fun h=>hy ((weight_in_thresholdBand D y).mp h))
      rw [funext ha,covariance_const_right hw,abs_zero]
    · obtain ⟨a,ha⟩:=randomOutput_outside_constant D mode (fun h=>hx ((weight_in_thresholdBand D x).mp h))
      rw [funext ha,covariance_const_left hw,abs_zero]

end R572
