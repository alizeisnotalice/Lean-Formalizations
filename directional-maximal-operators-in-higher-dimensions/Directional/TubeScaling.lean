module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.MeasureTheory.Constructions.Pi
public import Directional.BoxFourier
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! ## Directional.ActualArcs -/

@[expose] public section

namespace Directional
open Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩
abbrev Phase := AddCircle (1:ℝ)
local instance : IsProbabilityMeasure (volume : Measure Phase) :=
  ⟨by simp⟩

def phaseArc (a b:ℝ):Set Phase := ((↑):ℝ→Phase) '' Ioo a b

theorem phaseArc_open (a b:ℝ):IsOpen (phaseArc a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

lemma phase_coe_inj_Ioc {s t:ℝ} (hs:s∈Ioc (0:ℝ) 1) (ht:t∈Ioc (0:ℝ) 1)
    (he:(s:Phase)=(t:Phase)):s=t:=by
  have H:= (AddCircle.equivIoc (1:ℝ) 0).symm.injective
    (show (AddCircle.equivIoc (1:ℝ) 0).symm ⟨s,by simpa using hs⟩ =
      (AddCircle.equivIoc (1:ℝ) 0).symm ⟨t,by simpa using ht⟩ from he)
  exact congrArg Subtype.val H

theorem phaseArc_mass {a b:ℝ} (ha:0≤ a) (hb:b≤1):
    volume (phaseArc a b)=ENNReal.ofReal (b-a):=by
  rw [AddCircle.add_projection_respects_measure (T:=(1:ℝ)) 0 (phaseArc_open a b).measurableSet]
  have hE:QuotientAddGroup.mk ⁻¹' phaseArc a b ∩ Ioc (0:ℝ) (0+1)=Ioo a b:=by
    ext t
    constructor
    · rintro ⟨⟨s,hs,he⟩,ht⟩
      have hsI:s∈Ioc (0:ℝ) 1:=⟨ha.trans_lt hs.1,hs.2.le.trans hb⟩
      have htI:t∈Ioc (0:ℝ) 1:=by simpa using ht
      have hst:=phase_coe_inj_Ioc hsI htI he
      simpa [←hst] using hs
    · intro ht
      exact ⟨⟨t,ht,rfl⟩,⟨ha.trans_lt ht.1,by simpa using ht.2.le.trans hb⟩⟩
  rw [hE,Real.volume_Ioo]

def edgeArc (e x:ℝ) (i:Bool):Set Phase :=
  if i then {u | u-(x:Phase)∈phaseArc (1/2+e) (1-e)}
  else phaseArc e (1/2-e)

lemma edgeArc_open (e x:ℝ) (i:Bool):IsOpen (edgeArc e x i):=by
  cases i
  · exact phaseArc_open _ _
  · change IsOpen ((fun u:Phase=>u-(x:Phase)) ⁻¹' phaseArc (1/2+e) (1-e))
    exact (phaseArc_open _ _).preimage (continuous_id.sub continuous_const)

lemma edgeArc_mass {e x:ℝ} (he:0≤ e) (he1:e<1/4) (i:Bool):
    volume (edgeArc e x i)=ENNReal.ofReal (1/2-2*e):=by
  cases i
  · change volume (phaseArc e (1/2-e))=_
    rw [phaseArc_mass he (by linarith)]
    congr 1;ring
  · change volume ((fun u:Phase=>u-(x:Phase)) ⁻¹' phaseArc (1/2+e) (1-e))=_
    have hmp:MeasurePreserving (fun u:Phase=>u-(x:Phase)) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Phase) (-(x:Phase))
    rw [hmp.measure_preimage (phaseArc_open _ _).measurableSet.nullMeasurableSet,
      phaseArc_mass (by linarith) (by linarith)]
    congr 1;ring

lemma phase_sub_coe (s t:ℝ): ((s:Phase)-(t:Phase))=((s-t:ℝ):Phase):=by
  rw [AddCircle.coe_sub]

theorem exact_arc_intersection {x:ℝ} (hx:0<x) (hx1:x<1/2):
    edgeArc 0 x false ∩ edgeArc 0 x true=phaseArc 0 x:=by
  ext u
  constructor
  · rintro ⟨h0,h1⟩
    change u∈phaseArc 0 (1/2-0) at h0
    change u-(x:Phase)∈phaseArc (1/2+0) (1-0) at h1
    simp only [sub_zero,add_zero] at h0 h1
    obtain ⟨t,ht,rfl⟩:=h0
    obtain ⟨s,hs,he⟩:=h1
    have htx:t<x:=by
      by_contra! H
      by_cases H':t=x
      · rw [H',sub_self] at he
        have H1:((1:ℝ):Phase)=(0:Phase):=AddCircle.coe_period (1:ℝ)
        have hst:=phase_coe_inj_Ioc
          (show s∈Ioc (0:ℝ) 1 from ⟨by linarith [hs.1],hs.2.le⟩)
          (show (1:ℝ)∈Ioc (0:ℝ) 1 by norm_num) (he.trans H1.symm)
        linarith [hs.2]
      · have ht1:s∈Ioc (0:ℝ) 1:=⟨by linarith [hs.1],hs.2.le⟩
        have ht2:t-x∈Ioc (0:ℝ) 1:=⟨sub_pos.mpr (lt_of_le_of_ne H (Ne.symm H')),
          by linarith [ht.2]⟩
        rw [phase_sub_coe] at he
        have hst:=phase_coe_inj_Ioc ht1 ht2 he
        linarith [hs.1,ht.2]
    exact ⟨t,⟨ht.1,htx⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨?_,?_⟩
    · exact ⟨t,⟨ht.1,by simpa using ht.2.trans hx1⟩,rfl⟩
    · change (t:Phase)-(x:Phase)∈phaseArc (1/2+0) (1-0)
      refine ⟨t-x+1,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
      rw [phase_sub_coe]
      exact AddCircle.coe_add_period (1:ℝ) (t-x)

def edgeOverlap (e x:ℝ):ℝ :=
  (volume (edgeArc e x false ∩ edgeArc e x true)).toReal

theorem edgeOverlap_zero {x:ℝ} (hx:0<x) (hx1:x<1/2):
    edgeOverlap 0 x=x:=by
  unfold edgeOverlap
  rw [exact_arc_intersection hx hx1,phaseArc_mass (by norm_num) (by linarith),sub_zero,ENNReal.toReal_ofReal hx.le]

lemma edgeArc_subset_zero {e:ℝ} (he:0≤ e) (x:ℝ) (i:Bool):
    edgeArc e x i⊆edgeArc 0 x i:=by
  cases i
  · apply image_mono
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro u hu
    change u-(x:Phase)∈phaseArc (1/2+e) (1-e) at hu
    change u-(x:Phase)∈phaseArc (1/2+0) (1-0)
    exact image_mono (show Ioo (1/2+e) (1-e)⊆Ioo (1/2+0) (1-0) from
      fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩) hu

theorem edgeOverlap_bound {e x:ℝ} (he:0≤ e) (hx:0<x) (hx1:x<1/2):
    0≤ edgeOverlap e x ∧ edgeOverlap e x≤ x:=by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (inter_subset_inter
    (edgeArc_subset_zero he x false) (edgeArc_subset_zero he x true)))).trans_eq (edgeOverlap_zero hx hx1)
end
end Directional

end

/-! ## Directional.Survival -/

@[expose] public section
namespace Directional
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (volume : Measure Phase) := ⟨by simp⟩

/-- Actual independent product of the circle coordinate at each internal
vertex. There are 2^n−1 factors, not independent coordinates for the
two sibling edges. -/
def PhaseSpace : ℕ → Type
  | 0 => Unit
  | n+1 => Phase × (PhaseSpace n × PhaseSpace n)

instance phaseMeasurable : (n:ℕ)→MeasurableSpace (PhaseSpace n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n+1 => by
    letI:=phaseMeasurable n
    exact inferInstanceAs (MeasurableSpace (Phase × (PhaseSpace n × PhaseSpace n)))

def phaseMeasure : (n:ℕ) → Measure (PhaseSpace n)
  | 0 => Measure.dirac ()
  | n+1 => (volume:Measure Phase).prod ((phaseMeasure n).prod (phaseMeasure n))

instance phaseProbability : (n:ℕ) → IsProbabilityMeasure (phaseMeasure n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | n+1 => by
    letI:=phaseProbability n
    exact inferInstanceAs (IsProbabilityMeasure ((volume:Measure Phase).prod
      ((phaseMeasure n).prod (phaseMeasure n))))

def accessible : (n:ℕ) → ℝ → ℝ → Set (PhaseSpace n)
  | 0,_,_ => univ
  | n+1,e,x =>
    (edgeArc e x false ×ˢ (accessible n e x ×ˢ univ)) ∪
    (edgeArc e x true ×ˢ (univ ×ˢ accessible n e x))

theorem accessible_measurable (n:ℕ) (e x:ℝ):MeasurableSet (accessible n e x):=by
  induction n with
  | zero=> exact MeasurableSet.univ
  | succ n ih =>
    exact ((edgeArc_open e x false).measurableSet.prod (ih.prod MeasurableSet.univ)).union
      ((edgeArc_open e x true).measurableSet.prod (MeasurableSet.univ.prod ih))

lemma edgeArc_mass_real {e x:ℝ} (he:0≤ e) (he1:e<1/4) (i:Bool):
    (volume:Measure Phase).real (edgeArc e x i)=1/2-2*e:=by
  rw [measureReal_def,edgeArc_mass he he1 i,ENNReal.toReal_ofReal (by linarith)]

/-- Literal Lemma 7.1: one parent phase and two independent actual
subtree phase samples, exact union inclusion-exclusion. -/
theorem actual_survival_vertex {L R:Type*} [MeasurableSpace L] [MeasurableSpace R]
    (μ:Measure L) (ν:Measure R) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U:Set L) (W:Set R) (hU:MeasurableSet U) (hW:MeasurableSet W)
    {e x:ℝ} (he:0≤ e) (he1:e<1/4):
    ((volume:Measure Phase).prod (μ.prod ν)).real
      ((edgeArc e x false ×ˢ (U ×ˢ univ)) ∪ (edgeArc e x true ×ˢ (univ ×ˢ W))) =
      (1/2-2*e)*(μ.real U+ν.real W)-edgeOverlap e x*μ.real U*ν.real W := by
  let A := edgeArc e x false ×ˢ (U ×ˢ (univ:Set R))
  let B := edgeArc e x true ×ˢ ((univ:Set L) ×ˢ W)
  have hB:MeasurableSet B:=(edgeArc_open e x true).measurableSet.prod (MeasurableSet.univ.prod hW)
  have hInter:A∩B=(edgeArc e x false∩edgeArc e x true) ×ˢ (U ×ˢ W):=by
    ext p
    simp [A,B,mem_prod]
    tauto
  let μ₀:Measure (Phase × (L×R)) := (volume:Measure Phase).prod (μ.prod ν)
  have h:=measureReal_union_add_inter (μ:=μ₀) (s:=A) hB
  rw [hInter] at h
  dsimp [μ₀,A,B] at h
  have hu : μ.real (univ:Set L)=1:=by simp [measureReal_def]
  have hw : ν.real (univ:Set R)=1:=by simp [measureReal_def]
  simp only [measureReal_prod_prod,hu,hw,mul_one,one_mul] at h
  rw [edgeArc_mass_real he he1 false,edgeArc_mass_real he he1 true] at h
  change _+edgeOverlap e x*(μ.real U*ν.real W)=_ at h
  nlinarith [h]

def survivalProb (e x:ℝ) (n:ℕ):ℝ := (phaseMeasure n).real (accessible n e x)

theorem actual_survival_zero (e x:ℝ):survivalProb e x 0=1:=by simp [survivalProb,accessible]

theorem actual_survival_rec {e x:ℝ} (he:0≤ e) (he1:e<1/4) (n:ℕ):
    survivalProb e x (n+1)=(1-4*e)*survivalProb e x n-edgeOverlap e x*(survivalProb e x n)^2:=by
  unfold survivalProb
  rw [show (phaseMeasure (n+1)).real (accessible (n+1) e x)=
    ((volume:Measure Phase).prod ((phaseMeasure n).prod (phaseMeasure n))).real
      ((edgeArc e x false ×ˢ (accessible n e x ×ˢ univ)) ∪
       (edgeArc e x true ×ˢ (univ ×ˢ accessible n e x))) from rfl]
  rw [actual_survival_vertex _ _ _ _ (accessible_measurable n e x) (accessible_measurable n e x) he he1]
  ring

theorem actual_survival_bounds (e x:ℝ) (n:ℕ):0≤ survivalProb e x n ∧ survivalProb e x n≤1:=by
  constructor
  · exact ENNReal.toReal_nonneg
  · unfold survivalProb
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)

end
end Directional

end

/-! ## Directional.SurvivalBounds -/

@[expose] public section
namespace Directional
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1200000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩

lemma shortened_intersection {e x:ℝ} (he:0≤ e) (hx:0<x) (hx1:x<1/2):
    edgeArc e x false∩edgeArc e x true=phaseArc e (x-e):=by
  ext u
  constructor
  · intro hu
    have h0: u∈edgeArc 0 x false∩edgeArc 0 x true:=
      ⟨edgeArc_subset_zero he x false hu.1,edgeArc_subset_zero he x true hu.2⟩
    rw [exact_arc_intersection hx hx1] at h0
    obtain ⟨t,ht,rfl⟩:=h0
    have hf: (t:Phase)∈phaseArc e (1/2-e):=hu.1
    obtain ⟨v,hv,hev⟩:=hf
    have ht' : t∈Ioc (0:ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
    have hv' : v∈Ioc (0:ℝ) 1 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have heq:=phase_coe_inj_Ioc hv' ht' hev
    have hs:(t:Phase)-(x:Phase)∈phaseArc (1/2+e) (1-e):=hu.2
    obtain ⟨s,hs,hes⟩:=hs
    have hs':s∈Ioc (0:ℝ) 1:=⟨by linarith [hs.1],by linarith [hs.2]⟩
    have htx:t-x+1∈Ioc (0:ℝ) 1:=⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hse:(s:Phase)=((t-x+1:ℝ):Phase):=by rw [AddCircle.coe_add_period,←phase_sub_coe];exact hes
    have hst:=phase_coe_inj_Ioc hs' htx hse
    exact ⟨t,⟨by linarith [hv.1],by linarith [hs.2]⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    have hf:(t:Phase)∈phaseArc e (1/2-e):=⟨t,⟨ht.1,by linarith [ht.2]⟩,rfl⟩
    have hs:(t:Phase)-(x:Phase)∈phaseArc (1/2+e) (1-e):=by
      refine ⟨t-x+1,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
      rw [AddCircle.coe_add_period,←phase_sub_coe]
    exact ⟨hf,hs⟩

theorem actual_edgeOverlap_exact {e x:ℝ} (he:0≤ e) (hx:0<x) (hx1:x<1/2):
    edgeOverlap e x=max 0 (x-2*e):=by
  unfold edgeOverlap
  rw [shortened_intersection he hx hx1,phaseArc_mass he (by linarith),ENNReal.toReal_ofReal']
  rw [show x-e-e=x-2*e by ring,max_comm]

lemma survival_positive {e x:ℝ} (he:0≤ e) (he1:e≤1/200) (hx:0<x) (hx1:x<1/2) (n:ℕ):
    0<survivalProb e x n:=by
  induction n with
  | zero=>rw [actual_survival_zero];norm_num
  | succ n ih =>
    rw [actual_survival_rec he (by linarith) n]
    have H:=actual_survival_bounds e x n
    have C:=edgeOverlap_bound he hx hx1
    have hp:0<1-4*e-edgeOverlap e x*survivalProb e x n:=by
      have hh:edgeOverlap e x*survivalProb e x n≤ x:=by
        calc _≤ edgeOverlap e x*1:=mul_le_mul_of_nonneg_left H.2 C.1
             _≤ x:=by simpa using C.2
      linarith
    rw [show (1-4*e)*survivalProb e x n-edgeOverlap e x*(survivalProb e x n)^2=
      survivalProb e x n*(1-4*e-edgeOverlap e x*survivalProb e x n) by ring]
    exact mul_pos ih hp

lemma lateReciprocal_step {x:ℝ} (hx:1/4≤ x) (hx1:x<1/2) (n:ℕ):
    1/(survivalProb 0 x n)+1/4≤1/(survivalProb 0 x (n+1)):=by
  have hxp:0<x:=by linarith
  have hp:=survival_positive (by norm_num:0≤(0:ℝ)) (by norm_num: (0:ℝ)≤1/200) hxp hx1 n
  have hp' := survival_positive (by norm_num:0≤(0:ℝ)) (by norm_num: (0:ℝ)≤1/200) hxp hx1 (n+1)
  have hrec:=actual_survival_rec (by norm_num:0≤(0:ℝ)) (by norm_num: (0:ℝ)<1/4) n (x:=x)
  rw [edgeOverlap_zero hxp hx1] at hrec
  simp only [mul_zero,sub_zero,one_mul] at hrec
  let p:=survivalProb 0 x n
  have h1:0<1-x*p:=by nlinarith [(actual_survival_bounds 0 x n).2, mul_le_mul_of_nonneg_left (actual_survival_bounds 0 x n).2 hxp.le]
  have h2:1-x*p≤1:=by dsimp [p];nlinarith
  have H:1/survivalProb 0 x (n+1)=1/p+x/(1-x*p):=by
    rw [hrec]
    change 1/(p-x*p^2)=1/p+x/(1-x*p)
    have hden: p-x*p^2≠0:=by rw [show p-x*p^2=p*(1-x*p) by ring];exact mul_ne_zero hp.ne' h1.ne'
    have hp0 : p≠0 := hp.ne'
    rw [show p-x*p^2=p*(1-x*p) by ring]
    have h1' : 1-p*x≠0 := by simpa only [mul_comm] using h1.ne'
    field_simp [hp0,h1.ne',h1'] <;> ring
  rw [H]
  have hh:(1/4:ℝ)≤ x/(1-x*p):=(le_div_iff₀ h1).mpr (by linarith)
  exact add_le_add_right hh (1/p)

theorem late_actual_probability_bound {x:ℝ} (hx:1/4≤ x) (hx1:x<1/2) (n:ℕ):
    survivalProb 0 x n≤4/((n:ℝ)+4):=by
  have hxp:0<x:=by linarith
  have hrec:∀ j:ℕ,1+(j:ℝ)/4≤1/survivalProb 0 x j:=by
    intro j
    induction j with
    | zero=>simp [actual_survival_zero]
    | succ j ih =>
      have H:=lateReciprocal_step hx hx1 j
      push_cast
      linarith
  have hp:=survival_positive (by norm_num:0≤(0:ℝ)) (by norm_num: (0:ℝ)≤1/200) hxp hx1 n
  have H: (1+(n:ℝ)/4)*survivalProb 0 x n≤1:=(le_div_iff₀ hp).mp (hrec n)
  apply (le_div_iff₀ (by positivity : 0<(n:ℝ)+4)).mpr
  nlinarith

def arcMargin (n:ℕ):ℝ:=1/(100*(n:ℝ))
lemma arcMargin_nonneg (n:ℕ):0≤ arcMargin n:=by unfold arcMargin;positivity
lemma arcMargin_small {n:ℕ} (hn:2≤ n):arcMargin n≤1/200:=by
  have hn':(2:ℝ)≤ n:=by exact_mod_cast hn
  unfold arcMargin
  apply (div_le_iff₀ (by positivity :0<100*(n:ℝ))).mpr
  nlinarith

theorem early_actual_probability_bound {n:ℕ} (hn:2≤ n) {x:ℝ} (hx:0<x) (hx1:x<1/16):
    1/(2+8*(n:ℝ)*x)≤ survivalProb (arcMargin n) x n:=by
  let e:=arcMargin n
  let a:=1-4*e
  let q:=edgeOverlap e x
  let p:=survivalProb e x
  have he:0≤ e:=arcMargin_nonneg n
  have hes:e≤1/200:=arcMargin_small hn
  have hap:0<a:=by dsimp [a];linarith
  have ha1:a≤1:=by dsimp [a];linarith
  have hq0:0≤ q:=(edgeOverlap_bound he hx (by linarith)).1
  have hqx:q≤ x:=(edgeOverlap_bound he hx (by linarith)).2
  have hpp:∀ j,0<p j:=fun j=>survival_positive he hes hx (by linarith) j
  have hp1:∀ j,p j≤1:=fun j=>(actual_survival_bounds e x j).2
  have hA:∀ j:ℕ, a-q*p j≥1/2:=by
    intro j
    have hh:q*p j≤ q:=(mul_le_mul_of_nonneg_left (hp1 j) hq0).trans_eq (mul_one q)
    dsimp [a]
    linarith
  have hstep:∀ j:ℕ,a^(j+1)/p (j+1)≤ a^j/p j+2*x:=by
    intro j
    have hrec:p (j+1)=a*p j-q*(p j)^2:=actual_survival_rec he (by linarith) j
    have h1:0<a-q*p j:=lt_of_lt_of_le (by norm_num) (hA j)
    have heq:a^(j+1)/p (j+1)=a^j/p j+a^j*q/(a-q*p j):=by
      rw [hrec,pow_succ]
      have hden:a*p j-q*(p j)^2≠0:=by
        rw [show a*p j-q*(p j)^2=p j*(a-q*p j) by ring]
        exact mul_ne_zero (hpp j).ne' h1.ne'
      rw [show a*p j-q*(p j)^2=p j*(a-q*p j) by ring]
      have h1' : a-p j*q≠0 := by simpa only [mul_comm] using h1.ne'
      field_simp [(hpp j).ne',h1.ne',h1'] <;> ring
    rw [heq]
    apply add_le_add_right
    apply (div_le_iff₀ h1).mpr
    have hpq:a^j*q≤ q:=(mul_le_mul_of_nonneg_right (pow_le_one₀ hap.le ha1) hq0).trans_eq (one_mul _)
    have hprod:=mul_le_mul_of_nonneg_left (hA j) (show 0≤2*x by positivity)
    rw [show 2*x*(1/2:ℝ)=x by ring] at hprod
    exact hpq.trans (hqx.trans hprod)
  have hrec:∀ j:ℕ,a^j/p j≤1+2*(j:ℝ)*x:=by
    intro j
    induction j with
    | zero=>simp [p,actual_survival_zero]
    | succ j ih=>
      push_cast
      linarith [hstep j]
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have heeq:4*(n:ℝ)*e=1/25:=by dsimp [e,arcMargin];field_simp [hn'.ne'] <;> ring
  have hein:1-4*(n:ℝ)*e≤ a^n:=by
    have H:=one_add_mul_le_pow (a:= -4*e) (by linarith : (-2:ℝ)≤ -4*e) n
    rw [show 1+(-4*e)=a by dsimp [a];ring] at H
    convert H using 1 <;> ring
  rw [heeq] at hein
  have H: a^n≤(1+2*(n:ℝ)*x)*p n:=(div_le_iff₀ (hpp n)).mp (hrec n)
  apply (div_le_iff₀ (by positivity:0<2+8*(n:ℝ)*x)).mpr
  have hxnx:0≤(n:ℝ)*x*p n:=mul_nonneg (mul_nonneg hn'.le hx.le) (hpp n).le
  nlinarith

end
end Directional

end

/-! ## Directional.SurvivalMass -/

@[expose] public section

namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000

def continuousSurvival (e : ℝ) : ℕ→ℝ→ℝ
  | 0,_=>1
  | n+1,x=>(1-4*e)*continuousSurvival e n x-max 0 (x-2*e)*(continuousSurvival e n x)^2

lemma continuousSurvival_continuous (e:ℝ) (n:ℕ):Continuous (continuousSurvival e n):=by
  induction n with
  | zero=>exact continuous_const
  | succ n ih=>
    exact (continuous_const.mul ih).sub ((continuous_const.max (continuous_id.sub continuous_const)).mul (ih.pow 2))

lemma continuousSurvival_eq_actual {e x:ℝ} (he:0≤ e) (he1:e<1/4) (hx:0<x) (hx1:x<1/2)
    (n:ℕ):continuousSurvival e n x=survivalProb e x n:=by
  induction n with
  | zero=>rw [actual_survival_zero];rfl
  | succ n ih=>
    rw [continuousSurvival,actual_survival_rec he he1,actual_edgeOverlap_exact he hx hx1,ih]

theorem survival_integrableOn {e a b:ℝ} (he:0≤ e) (he1:e<1/4) (ha:0≤ a) (hb:b≤1/2) (n:ℕ):
    IntegrableOn (fun x=>survivalProb e x n) (Ioo a b) volume:=by
  have hC:IntegrableOn (continuousSurvival e n) (Icc a b) volume :=
    (continuousSurvival_continuous e n).integrableOn_Icc
  exact (hC.mono_set Ioo_subset_Icc_self).congr_fun (fun x hx=>
    continuousSurvival_eq_actual he he1 (ha.trans_lt hx.1) (hx.2.trans_le hb) n) measurableSet_Ioo

def lateMass (n:ℕ):ℝ:=∫ x in Ioo (1/4:ℝ) (3/8),survivalProb 0 x n
def earlyMass (n:ℕ):ℝ:=∫ x in Ioo (0:ℝ) (1/16),survivalProb (arcMargin n) x n

theorem actual_late_mass (n:ℕ):0<lateMass n ∧ lateMass n≤1/(2*((n:ℝ)+4)):=by
  let J:=Ioo (1/4:ℝ) (3/8)
  have hI:IntegrableOn (fun x=>survivalProb 0 x n) J volume:=
    survival_integrableOn (by norm_num) (by norm_num) (by norm_num) (by norm_num) n
  have hnon:0≤ᵐ[volume.restrict J] fun x=>survivalProb 0 x n:=
    ae_of_all _ fun x=>(actual_survival_bounds 0 x n).1
  refine ⟨?_,?_⟩
  · change 0<∫ x in J,survivalProb 0 x n
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnon hI).mpr
    have hpos:J⊆Function.support (fun x=>survivalProb 0 x n)∩J:=by
      intro x hx
      exact ⟨(survival_positive (by norm_num) (by norm_num) (by linarith [hx.1])
        (by linarith [hx.2]) n).ne',hx⟩
    apply lt_of_lt_of_le ?_ (measure_mono hpos)
    dsimp [J];rw [Real.volume_Ioo];norm_num
  · have H:=setIntegral_mono_on hI
      (show IntegrableOn (fun _ : ℝ=>4/((n:ℝ)+4)) J volume from integrableOn_const
        (by dsimp [J];rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo (fun x hx=>late_actual_probability_bound hx.1.le (by linarith [hx.2]) n)
    change lateMass n≤∫ _ in J,4/((n:ℝ)+4) at H
    apply H.trans_eq
    rw [setIntegral_const]
    simp [J,measureReal_def,Real.volume_Ioo] <;> norm_num
    have hn:0<(n:ℝ)+4:=by positivity
    field_simp [hn.ne'] <;> ring

lemma early_comparison_integrable {n:ℕ} (hn:2≤ n):
    IntegrableOn (fun x:ℝ=>1/(2+8*(n:ℝ)*x)) (Ioo 0 (1/16)) volume:=by
  have hC:ContinuousOn (fun x:ℝ=>1/(2+8*(n:ℝ)*x)) (Icc 0 (1/16)) :=
    continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) (fun x hx=>by
        exact ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num)
          (mul_nonneg (by positivity) hx.1)))
  exact hC.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma early_comparison_integral {n:ℕ} (hn:2≤ n):
    (∫ x in Ioo (0:ℝ) (1/16),1/(2+8*(n:ℝ)*x))=Real.log (1+(n:ℝ)/4)/(8*(n:ℝ)):=by
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/16)]
  simp only [one_div]
  rw [intervalIntegral.integral_comp_add_mul (f:=fun u:ℝ=>u⁻¹) (c:=8*(n:ℝ))
    (by positivity : 8*(n:ℝ)≠0) 2]
  simp only [mul_zero,add_zero,smul_eq_mul]
  rw [integral_inv_of_pos (by norm_num) (by positivity)]
  rw [show (2+8*(n:ℝ)*(16:ℝ)⁻¹)/2=1+(n:ℝ)/4 by ring]
  ring

theorem actual_early_mass {n:ℕ} (hn:2≤ n):
    earlyMass n≥Real.log (1+(n:ℝ)/4)/(8*(n:ℝ)):=by
  have he:=arcMargin_nonneg n
  have hI:=survival_integrableOn he (lt_of_le_of_lt (arcMargin_small hn) (by norm_num))
    (by norm_num: (0:ℝ)≤0) (by norm_num:(1/16:ℝ)≤1/2) n
  rw [←early_comparison_integral hn]
  exact setIntegral_mono_on (early_comparison_integrable hn) hI measurableSet_Ioo
    (fun x hx=>early_actual_probability_bound hn hx.1 hx.2)

lemma log_quarter_lower (n:ℕ):
    Real.log (1+(n:ℝ))/4≤ Real.log (1+(n:ℝ)/4):=by
  have hp:0<1+(n:ℝ):=by positivity
  have hq:0<1+(n:ℝ)/4:=by positivity
  have H:1+(n:ℝ)≤(1+(n:ℝ)/4)^4:=by
    nlinarith [sq_nonneg ((n:ℝ)),show 0≤(n:ℝ)^3 by positivity,
      show 0≤(n:ℝ)^4 by positivity]
  have hh:=Real.log_le_log hp H
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

/-- Exact probability gain of the actual torus model before its
equidistribution transport. The published box loss is factor 8. -/
theorem actual_survival_mass_gain {n:ℕ} (hn:2≤ n):
    0<lateMass n ∧ (Real.log (n+1:ℝ))/128≤ earlyMass n/(8*lateMass n):=by
  have hL:=actual_late_mass n
  have hF:=actual_early_mass hn
  have hlog:=log_quarter_lower n
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hlogp:0≤ Real.log (1+(n:ℝ)):=Real.log_nonneg (by linarith [hn'.le])
  have hF':Real.log (1+(n:ℝ))/(32*(n:ℝ))≤ earlyMass n:=by
    apply le_trans ?_ hF
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hn'.le]
  refine ⟨hL.1,?_⟩
  apply (le_div_iff₀ (mul_pos (by norm_num) hL.1 : 0<8*lateMass n)).mpr
  apply le_trans ?_ hF'
  have hh:lateMass n≤1/(2*(n:ℝ)):=hL.2.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have H:=mul_le_mul_of_nonneg_left hh (Real.log_nonneg (by linarith [hn'.le] : 1≤(n:ℝ)+1))
  rw [show Real.log ((n:ℝ)+1)=Real.log (1+(n:ℝ)) by rw [add_comm]] at H ⊢
  calc
    Real.log (1+(n:ℝ))/128*(8*lateMass n)
      = (1/16)*(Real.log (1+(n:ℝ))*lateMass n):=by ring
    _≤(1/16)*(Real.log (1+(n:ℝ))*(1/(2*(n:ℝ)))):=mul_le_mul_of_nonneg_left H (by norm_num)
    _=_:=by ring

end
end Directional

end

/-! ## Directional.IndexedSurvival -/

@[expose] public section
namespace Directional
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (volume : Measure Phase) := ⟨by simp⟩

/-- One distinct index per internal vertex of a full balanced tree. -/
def NodeIndex : ℕ→Type
  | 0=>Empty
  | n+1=>Option (NodeIndex n ⊕ NodeIndex n)

instance nodeFintype : (n:ℕ)→Fintype (NodeIndex n)
  | 0=>inferInstanceAs (Fintype Empty)
  | n+1=>by
    letI:=nodeFintype n
    exact inferInstanceAs (Fintype (Option (NodeIndex n ⊕ NodeIndex n)))

lemma nodeIndex_card (n:ℕ):Fintype.card (NodeIndex n)=2^n-1:=by
  induction n with
  | zero=>
    rw [pow_zero,Nat.sub_self]
    exact @Fintype.card_eq_zero (NodeIndex 0) _ (show IsEmpty Empty from inferInstance)
  | succ n ih=>
    change Fintype.card (Option (NodeIndex n ⊕ NodeIndex n))=_
    rw [Fintype.card_option,Fintype.card_sum,ih,pow_succ]
    have hp:0<2^n:=by positivity
    omega

abbrev IndexedPhase (n:ℕ) := NodeIndex n→Phase

def indexedHaar (n:ℕ):Measure (IndexedPhase n):=Measure.pi (fun _=>volume)
instance indexedProbability (n:ℕ):IsProbabilityMeasure (indexedHaar n):=by
  unfold indexedHaar
  infer_instance

def flattenPhase : (n:ℕ)→IndexedPhase n→PhaseSpace n
  | 0,_=>()
  | n+1,U=>(U none,flattenPhase n (fun i=>U (some (Sum.inl i))),
    flattenPhase n (fun i=>U (some (Sum.inr i))))

lemma flattenPhase_preserving (n:ℕ):
    MeasurePreserving (flattenPhase n) (indexedHaar n) (phaseMeasure n):=by
  induction n with
  | zero=>
    change MeasurePreserving (fun _ : IndexedPhase 0=>()) (indexedHaar 0) (Measure.dirac ())
    refine ⟨measurable_const,?_⟩
    rw [Measure.map_const,measure_univ,one_smul]
  | succ n ih=>
    let μ:Measure Phase:=volume
    let π:Measure (NodeIndex n→Phase):=indexedHaar n
    let πs:Measure ((NodeIndex n⊕NodeIndex n)→Phase):=Measure.pi (fun _=>μ)
    let Eo:=MeasurableEquiv.piOptionEquivProd (fun _ : Option (NodeIndex n⊕NodeIndex n)=>Phase)
    let Es:=MeasurableEquiv.sumPiEquivProdPi (fun _ : NodeIndex n⊕NodeIndex n=>Phase)
    have h0:MeasurePreserving Eo.symm (πs.prod μ) (indexedHaar (n+1)):=
      ⟨Eo.symm.measurable,Measure.pi_map_piOptionEquivProd (fun _=>μ)⟩
    have h1:MeasurePreserving Eo (indexedHaar (n+1)) (πs.prod μ):=h0.symm
    have h2:MeasurePreserving (Prod.swap : ((NodeIndex n⊕NodeIndex n)→Phase)×Phase→Phase×((NodeIndex n⊕NodeIndex n)→Phase))
        (πs.prod μ) (μ.prod πs):=Measure.measurePreserving_swap
    have h3:MeasurePreserving Es πs (π.prod π):=
      measurePreserving_sumPiEquivProdPi (fun _=>μ)
    have h4:MeasurePreserving (Prod.map id Es) (μ.prod πs) (μ.prod (π.prod π)):=
      (MeasurePreserving.id μ).prod h3
    have h5:MeasurePreserving (Prod.map id (Prod.map (flattenPhase n) (flattenPhase n)))
      (μ.prod (π.prod π)) (μ.prod ((phaseMeasure n).prod (phaseMeasure n))):=
      (MeasurePreserving.id μ).prod (ih.prod ih)
    have H:=h5.comp (h4.comp (h2.comp h1))
    exact H

/-- The same event as the recursive product model, on the actual
finite dimensional torus of phase functions indexed by vertices. -/
def indexedAccessible (n:ℕ) (e x:ℝ):Set (IndexedPhase n):=
    (flattenPhase n) ⁻¹' accessible n e x

lemma indexedAccessible_zero (e x:ℝ):indexedAccessible 0 e x=univ:=rfl

lemma indexedAccessible_succ (n:ℕ) (e x:ℝ):
    indexedAccessible (n+1) e x=
      ({U | U none∈edgeArc e x false} ∩
        ((fun U i=>U (some (Sum.inl i))) ⁻¹' indexedAccessible n e x)) ∪
      ({U | U none∈edgeArc e x true} ∩
        ((fun U i=>U (some (Sum.inr i))) ⁻¹' indexedAccessible n e x)):=by
  ext U
  change ((U none∈edgeArc e x false ∧ flattenPhase n (fun i=>U (some (Sum.inl i)))∈accessible n e x ∧
      (flattenPhase n (fun i=>U (some (Sum.inr i))))∈(univ:Set (PhaseSpace n))) ∨
    (U none∈edgeArc e x true ∧ (flattenPhase n (fun i=>U (some (Sum.inl i))))∈(univ:Set (PhaseSpace n)) ∧
      flattenPhase n (fun i=>U (some (Sum.inr i)))∈accessible n e x)) ↔
    ((U none∈edgeArc e x false ∧ flattenPhase n (fun i=>U (some (Sum.inl i)))∈accessible n e x) ∨
      (U none∈edgeArc e x true ∧ flattenPhase n (fun i=>U (some (Sum.inr i)))∈accessible n e x))
  simp

theorem indexedAccessible_open (n:ℕ) (e x:ℝ):IsOpen (indexedAccessible n e x):=by
  induction n with
  | zero=>rw [indexedAccessible_zero];exact isOpen_univ
  | succ n ih=>
    rw [indexedAccessible_succ]
    have hL:Continuous (fun (U:IndexedPhase (n+1)) (i:NodeIndex n)=>U (some (Sum.inl i))) :=
      continuous_pi (fun _=>continuous_apply _)
    have hR:Continuous (fun (U:IndexedPhase (n+1)) (i:NodeIndex n)=>U (some (Sum.inr i))) :=
      continuous_pi (fun _=>continuous_apply _)
    exact (((edgeArc_open e x false).preimage (continuous_apply none)).inter
      (ih.preimage hL)).union (((edgeArc_open e x true).preimage (continuous_apply none)).inter
      (ih.preimage hR))

theorem indexed_survival_probability (n:ℕ) (e x:ℝ):
    (indexedHaar n).real (indexedAccessible n e x)=survivalProb e x n:=by
  unfold indexedAccessible survivalProb
  simp only [measureReal_def]
  rw [(flattenPhase_preserving n).measure_preimage (accessible_measurable n e x).nullMeasurableSet]

end
end Directional

end

/-! ## Directional.TorusBoundary -/

@[expose] public section
namespace Directional
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (volume : Measure Phase) := ⟨by simp⟩

theorem phaseArc_frontier_subset (a b:ℝ):
    frontier (phaseArc a b)⊆{(a:Phase),(b:Phase)}:=by
  have hcl:closure (phaseArc a b)⊆((↑):ℝ→Phase) '' Icc a b:=
    closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed
  intro u hu
  rw [frontier,(phaseArc_open a b).interior_eq] at hu
  obtain ⟨t,ht,rfl⟩:=hcl hu.1
  by_cases ha:t=a
  · simp [ha]
  by_cases hb:t=b
  · simp [hb]
  exact False.elim (hu.2 ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ha),lt_of_le_of_ne ht.2 hb⟩,rfl⟩)

theorem phase_singleton_null (u:Phase):volume {u}=0:=by
  let t:=(AddCircle.equivIoc (1:ℝ) 0 u)
  have ht:(t.val:Phase)=u:=(AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply u
  rw [AddCircle.add_projection_respects_measure (T:=(1:ℝ)) 0 (measurableSet_singleton u)]
  have he:QuotientAddGroup.mk ⁻¹' ({u}:Set Phase)∩Ioc (0:ℝ) (0+1)={t.val}:=by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_singleton_iff]
    constructor
    · rintro ⟨hx,hI⟩
      exact phase_coe_inj_Ioc (by simpa using hI) (by simpa using t.property) (hx.trans ht.symm)
    · rintro rfl
      exact ⟨ht,t.property⟩
  rw [he,measure_singleton]

theorem phaseArc_frontier_null (a b:ℝ):volume (frontier (phaseArc a b))=0:=by
  apply measure_mono_null (phaseArc_frontier_subset a b)
  exact measure_union_null (phase_singleton_null (a:Phase)) (phase_singleton_null (b:Phase))

theorem edgeArc_frontier_null (e x:ℝ) (i:Bool):volume (frontier (edgeArc e x i))=0:=by
  cases i
  · exact phaseArc_frontier_null _ _
  · change volume (frontier ((fun u:Phase=>u-(x:Phase)) ⁻¹' phaseArc (1/2+e) (1-e)))=0
    apply measure_mono_null ((continuous_id.sub continuous_const).frontier_preimage_subset _)
    have hmp:MeasurePreserving (fun u:Phase=>u-(x:Phase)) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Phase) (-(x:Phase))
    change volume ((fun u:Phase=>u-(x:Phase)) ⁻¹' frontier (phaseArc (1/2+e) (1-e)))=0
    rw [hmp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet,phaseArc_frontier_null]

def arcBoundary (e x:ℝ):Set Phase:=frontier (edgeArc e x false) ∪ frontier (edgeArc e x true)

theorem arcBoundary_null (e x:ℝ):volume (arcBoundary e x)=0 :=
  measure_union_null (edgeArc_frontier_null e x false) (edgeArc_frontier_null e x true)

def indexedBoundary (n:ℕ) (e x:ℝ):Set (IndexedPhase n):=
  ⋃ v:NodeIndex n, (fun U=>U v) ⁻¹' arcBoundary e x

lemma indexedBoundary_mem {n:ℕ} {e x:ℝ} {U:IndexedPhase n}:
    U∈indexedBoundary n e x↔∃ v:NodeIndex n,U v∈arcBoundary e x:=by
  simp [indexedBoundary]

theorem indexed_accessible_frontier (n:ℕ) (e x:ℝ):
    frontier (indexedAccessible n e x)⊆indexedBoundary n e x:=by
  induction n with
  |zero=>rw [indexedAccessible_zero,frontier_univ];exact empty_subset _
  |succ n ih=>
    let A:Set (IndexedPhase (n+1)) := (fun U=>U none) ⁻¹' edgeArc e x false
    let B:Set (IndexedPhase (n+1)) := (fun U=>U none) ⁻¹' edgeArc e x true
    let L:IndexedPhase (n+1)→IndexedPhase n:=fun U i=>U (some (Sum.inl i))
    let R:IndexedPhase (n+1)→IndexedPhase n:=fun U i=>U (some (Sum.inr i))
    let C:=L ⁻¹' indexedAccessible n e x
    let D:=R ⁻¹' indexedAccessible n e x
    have hA:frontier A⊆indexedBoundary (n+1) e x:=by
      intro U hU
      have H:U none∈frontier (edgeArc e x false):=
        (continuous_apply none).frontier_preimage_subset _ hU
      exact indexedBoundary_mem.mpr ⟨none,Or.inl H⟩
    have hB:frontier B⊆indexedBoundary (n+1) e x:=by
      intro U hU
      have H:U none∈frontier (edgeArc e x true):=
        (continuous_apply none).frontier_preimage_subset _ hU
      exact indexedBoundary_mem.mpr ⟨none,Or.inr H⟩
    have hC:frontier C⊆indexedBoundary (n+1) e x:=by
      intro U hU
      have hL:Continuous L:=continuous_pi (fun _=>continuous_apply _)
      have H:L U∈frontier (indexedAccessible n e x):=hL.frontier_preimage_subset _ hU
      obtain ⟨i,hi⟩:=indexedBoundary_mem.mp (ih H)
      exact indexedBoundary_mem.mpr ⟨some (Sum.inl i),hi⟩
    have hD:frontier D⊆indexedBoundary (n+1) e x:=by
      intro U hU
      have hR:Continuous R:=continuous_pi (fun _=>continuous_apply _)
      have H:R U∈frontier (indexedAccessible n e x):=hR.frontier_preimage_subset _ hU
      obtain ⟨i,hi⟩:=indexedBoundary_mem.mp (ih H)
      exact indexedBoundary_mem.mpr ⟨some (Sum.inr i),hi⟩
    rw [indexedAccessible_succ]
    change frontier ((A∩C)∪(B∩D))⊆_
    exact (frontier_union_subset _ _).trans (union_subset
      (inter_subset_left.trans ((frontier_inter_subset _ _).trans
        (union_subset (inter_subset_left.trans hA) (inter_subset_right.trans hC))))
      (inter_subset_right.trans ((frontier_inter_subset _ _).trans
        (union_subset (inter_subset_left.trans hB) (inter_subset_right.trans hD)))))

lemma indexed_eval_null {n:ℕ} (v:NodeIndex n) {A:Set Phase} (hA:volume A=0):
    indexedHaar n ((fun U=>U v) ⁻¹' A)=0:=by
  classical
  have he:(fun U:IndexedPhase n=>U v) ⁻¹' A=Set.pi univ (fun j=>if j=v then A else univ):=by
    ext U
    simp only [mem_preimage,mem_pi,mem_univ,forall_true_left]
    constructor
    · intro h j; by_cases hj:j=v <;> simp [hj,h]
    · intro h; simpa using h v
  rw [he,indexedHaar,Measure.pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  simp [hA]

theorem indexed_accessible_null_frontier (n:ℕ) (e x:ℝ):
    indexedHaar n (frontier (indexedAccessible n e x))=0:=by
  apply measure_mono_null (indexed_accessible_frontier n e x)
  exact measure_iUnion_null (fun v=>indexed_eval_null v (arcBoundary_null e x))

end
end Directional

end

/-! ## Directional.Equidistribution -/

@[expose] public section

namespace Directional
open MeasureTheory Set Filter Complex
open scoped ENNReal Topology InnerProductSpace ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1800000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=⟨by simp⟩

/-- Genuine integer nonresonance, exactly the frequency condition in
the manuscript. -/
def Nonresonant {I:Type*} [Fintype I] {d:ℕ} (ξ:I→Fin d→ℝ):Prop :=
  ∀ k:I→ℤ,k≠0→∃ j:Fin d,∑ v,(k v:ℝ)*ξ v j≠0

lemma haar_circle_volume_eq : (volume:Measure UnitAddCircle)=AddCircle.haarAddCircle:=by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

theorem torusHaar_character_integral {I:Type*} [Fintype I] (k:I→ℤ):
    (∫ U,UnitAddTorus.mFourier k U ∂(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure)=
      if k=0 then (1:ℂ) else 0:=by
  classical
  have H:⟪UnitAddTorus.mFourierLp 2 (0:I→ℤ),UnitAddTorus.mFourierLp 2 k⟫_ℂ=
      (if (0:I→ℤ)=k then (1:ℂ) else 0):=
    (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d:=I))) 0 k
  simp only [ContinuousMap.inner_toLp,←UnitAddTorus.mFourier_neg,←UnitAddTorus.mFourier_add,
    neg_zero,zero_add] at H
  unfold torusHaar
  simp only [ProbabilityMeasure.toMeasure,haar_circle_volume_eq,eq_comm] at *
  rw [add_zero] at H
  change (if k=0 then (1:ℂ) else 0)=(∫ U:UnitAddTorus I,UnitAddTorus.mFourier k U ∂Measure.pi (fun _=>AddCircle.haarAddCircle)) at H
  exact H

theorem actual_phaseFourier_tendsto {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (hξ:Nonresonant ξ) (x:ℝ) (k:I→ℤ):
    Tendsto (fun R=>∫ U,UnitAddTorus.mFourier k U ∂(phasePush a ξ x R).toMeasure)
      atTop (𝓝 (∫ U,UnitAddTorus.mFourier k U ∂(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure)):=by
  classical
  rw [torusHaar_character_integral]
  simp_rw [actual_phaseFourier_average]
  by_cases h:k=0
  · subst k
    simp [osc,boxAvgOsc_zero]
  · rw [if_neg h]
    let f:Fin d→ℝ:=fun j=>2*Real.pi*∑ v,(k v:ℝ)*ξ v j
    let g:Fin d→ℂ:=fun j=>if f j=0 then 1 else 0
    have H:∀ j:Fin d,Tendsto (boxAvgOsc (f j)) atTop (𝓝 (g j)):=by
      intro j
      by_cases hj:f j=0
      · rw [show g j=1 by simp [g,hj],hj,show boxAvgOsc 0=(fun _=>1) from funext boxAvgOsc_zero]
        exact tendsto_const_nhds
      · simpa [g,hj] using actual_boxAvgOsc_tendsto hj
    have Hprod:=tendsto_finsetProd (Finset.univ:Finset (Fin d)) (fun j _=>H j)
    obtain ⟨j,hj⟩:=hξ k h
    have hfj:f j≠0:=mul_ne_zero (by positivity : 2*Real.pi≠0) hj
    have hp:∏ j,g j=0:=Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g,hfj])
    rw [hp] at Hprod
    simpa [f] using Hprod.const_mul (osc (2*Real.pi*∑ v,(k v:ℝ)*a v) x)

section Approximation
variable {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]

lemma compactContinuous_integrable (μ:Measure Ω) [IsFiniteMeasure μ] (f:C(Ω,ℂ)):
    Integrable f μ:=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma probability_integral_lipschitz (μ:Measure Ω) [IsProbabilityMeasure μ] (f g:C(Ω,ℂ)):
    ‖(∫ u,f u ∂μ)-(∫ u,g u ∂μ)‖≤‖f-g‖:=by
  rw [←integral_sub (compactContinuous_integrable μ f) (compactContinuous_integrable μ g)]
  have H:=norm_integral_le_of_norm_le_const (μ:=μ) (C:=‖f-g‖)
    (ae_of_all _ fun u=>(f-g).norm_coe_le_norm u)
  simpa [measureReal_def] using H
end Approximation

theorem actual_phase_span_tendsto {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (hξ:Nonresonant ξ) (x:ℝ)
    (g:C(UnitAddTorus I,ℂ)) (hg:g∈Submodule.span ℂ (range UnitAddTorus.mFourier)):
    Tendsto (fun R=>∫ U,g U ∂(phasePush a ξ x R).toMeasure)
      atTop (𝓝 (∫ U,g U ∂(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure)):=by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩:=hf
    exact actual_phaseFourier_tendsto a ξ hξ x k
  | zero=>simp
  | add f g hf hg ihf ihg =>
    simp only [ContinuousMap.add_apply]
    simp_rw [integral_add (compactContinuous_integrable _ f) (compactContinuous_integrable _ g)]
    exact ihf.add ihg
  | smul c f hf ih =>
    simp only [ContinuousMap.smul_apply]
    simp_rw [integral_smul]
    exact ih.const_smul c

/-- Literal equidistribution of actual probability measures on the
finite product of unit circles under nonresonant phase linear map,
for the full real limiting box radius, using Stone-Weierstrass and
the exact Fourier integral. -/
theorem actual_phase_equidistribution {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (hξ:Nonresonant ξ) (x:ℝ):
    Tendsto (phasePush a ξ x) atTop (𝓝 (torusHaar:ProbabilityMeasure (UnitAddTorus I))):=by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  let F:=f.toContinuousMap
  change Tendsto (fun R=>∫ u,F u ∂(phasePush a ξ x R).toMeasure) atTop
    (𝓝 (∫ u,F u ∂(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S:=Submodule.span ℂ (range (UnitAddTorus.mFourier (d:=I)))
  have hF:F∈closure (S:Set C(UnitAddTorus I,ℂ)):=by
    have he:S.topologicalClosure=⊤:=UnitAddTorus.span_mFourier_closure_eq_top
    have hc:F∈S.topologicalClosure:=by rw [he];trivial
    exact hc
  obtain ⟨g,hg,hfg⟩:=Metric.mem_closure_iff.mp hF (ε/3) (by positivity)
  have hgconv:=actual_phase_span_tendsto a ξ hξ x g hg
  have H:=Metric.tendsto_nhds.mp hgconv (ε/3) (by positivity)
  filter_upwards [H] with R hR
  let μ:Measure (UnitAddTorus I):=(phasePush a ξ x R).toMeasure
  let ν:Measure (UnitAddTorus I):=(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure
  let IF:=∫ u,F u ∂μ
  let IG:=∫ u,g u ∂μ
  let JF:=∫ u,F u ∂ν
  let JG:=∫ u,g u ∂ν
  have h1:dist IF IG≤‖F-g‖:=by rw [dist_eq_norm];exact probability_integral_lipschitz μ F g
  have h2:dist JG JF≤‖F-g‖:=by rw [dist_comm,dist_eq_norm];exact probability_integral_lipschitz ν F g
  have h3:dist IG JG<ε/3:=hR
  have hfg':‖F-g‖<ε/3:=by simpa [dist_eq_norm] using hfg
  change dist IF JF<ε
  have hh:dist IF JF≤ dist IF IG+(dist IG JG+dist JG JF):=
    (dist_triangle _ IG _).trans (add_le_add_right (dist_triangle _ JG _) _)
  linarith

theorem actual_accessible_equidistribution {d n:ℕ}
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (hξ:Nonresonant ξ) (e x:ℝ):
    Tendsto (fun R=>(phasePush a ξ x R).toMeasure.real (indexedAccessible n e x))
      atTop (𝓝 (survivalProb e x n)):=by
  have hconv:=actual_phase_equidistribution a ξ hξ x
  have hbdry:(torusHaar:ProbabilityMeasure (IndexedPhase n)).toMeasure
      (frontier (indexedAccessible n e x))=0:=indexed_accessible_null_frontier n e x
  have hraw:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hconv hbdry
  have hμ: (torusHaar:ProbabilityMeasure (IndexedPhase n)).toMeasure (indexedAccessible n e x)≠⊤:=
    measure_ne_top _ _
  have H: Tendsto (fun R=>(phasePush a ξ x R).toMeasure.real (indexedAccessible n e x))
      atTop (𝓝 ((indexedHaar n).real (indexedAccessible n e x))) :=
    (ENNReal.continuousAt_toReal hμ).tendsto.comp hraw
  exact (indexed_survival_probability n e x) ▸ H

end
end Directional

end

/-! ## Directional.Nonresonance -/

@[expose] public section
namespace Directional
open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def frequencyFunctional {I:Type*} [Fintype I] {d:ℕ} (k:I→ℤ) (j:Fin d):
    (I→Fin d→ℝ)→ₗ[ℝ] ℝ where
  toFun := fun ξ=>∑ v,(k v:ℝ)*ξ v j
  map_add' f g:=by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a f:=by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring

lemma frequencyFunctional_ker_proper {I:Type*} [Fintype I] {d:ℕ}
    {k:I→ℤ} (hk:k≠0) (j:Fin d):LinearMap.ker (frequencyFunctional k j)≠⊤:=by
  classical
  obtain ⟨v,hv⟩:=Function.ne_iff.mp hk
  let f:I→Fin d→ℝ:=fun i _=>if i=v then 1 else 0
  have hf:frequencyFunctional k j f=(k v:ℝ):=by
    change ∑ i,(k i:ℝ)*(if i=v then 1 else 0)=_
    simp [Finset.sum_ite_eq']
  intro htop
  have H:f∈LinearMap.ker (frequencyFunctional k j):=by rw [htop];trivial
  rw [LinearMap.mem_ker,hf] at H
  exact hv (by exact_mod_cast H)

lemma frequencyKernel_null {I:Type*} [Fintype I] {d:ℕ}
    {k:I→ℤ} (hk:k≠0) (j:Fin d):
    volume (LinearMap.ker (frequencyFunctional k j):Set (I→Fin d→ℝ))=0:=
  Measure.addHaar_submodule volume _ (frequencyFunctional_ker_proper hk j)

/-- Actual arbitrary-small perturbation, using countably many null
hyperplane kernels. The first transverse coordinate alone can be made
integer-nonresonant, hence the required vector condition follows. -/
theorem actual_nonresonance_perturbation {I:Type*} [Fintype I] {d:ℕ}
    (hd:0<d) (ξ0:I→Fin d→ℝ) {δ:ℝ} (hδ:0<δ):
    ∃ ξ:I→Fin d→ℝ,dist ξ ξ0<δ ∧ Nonresonant ξ:=by
  classical
  let j:Fin d:=⟨0,hd⟩
  let B:Set (I→Fin d→ℝ):=⋃ k:{k:I→ℤ // k≠0}, (LinearMap.ker (frequencyFunctional k.val j):Set (I→Fin d→ℝ))
  have hB:volume B=0:=measure_iUnion_null (fun k=>frequencyKernel_null k.property j)
  have hball:0<volume (ball ξ0 δ):=measure_ball_pos volume ξ0 hδ
  have hex:∃ ξ∈ball ξ0 δ,ξ∉B:=by
    by_contra! H
    exact hball.ne' (measure_mono_null (show ball ξ0 δ⊆B from H) hB)
  obtain ⟨ξ,hξ,havoid⟩:=hex
  refine ⟨ξ,hξ,fun k hk=>⟨j,?_⟩⟩
  intro H
  apply havoid
  exact mem_iUnion.mpr ⟨⟨k,hk⟩,H⟩

end
end Directional

end

/-! ## Directional.PhysicalWindows -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩

def jointAccessible (n:ℕ) (e:ℝ):Set (ℝ × IndexedPhase n) :=
  {z | z.2∈indexedAccessible n e z.1}

theorem jointAccessible_open (n:ℕ) (e:ℝ):IsOpen (jointAccessible n e):=by
  induction n with
  |zero=>
    have he:jointAccessible 0 e=univ:=by ext z;simp [jointAccessible,indexedAccessible_zero]
    rw [he]
    exact isOpen_univ
  |succ n ih=>
    let A:Set (ℝ×IndexedPhase (n+1)) :=
      (fun z:ℝ×IndexedPhase (n+1)=>z.2 none) ⁻¹' phaseArc e (1/2-e)
    let B:Set (ℝ×IndexedPhase (n+1)) :=
      (fun z:ℝ×IndexedPhase (n+1)=>z.2 none-(z.1:Phase)) ⁻¹' phaseArc (1/2+e) (1-e)
    let L := fun z:ℝ×IndexedPhase (n+1)=>(z.1,fun i:NodeIndex n=>z.2 (some (Sum.inl i)))
    let R := fun z:ℝ×IndexedPhase (n+1)=>(z.1,fun i:NodeIndex n=>z.2 (some (Sum.inr i)))
    have hA:IsOpen A:=(phaseArc_open _ _).preimage ((continuous_apply none).comp continuous_snd)
    have hB:IsOpen B:=(phaseArc_open _ _).preimage
      (((continuous_apply none).comp continuous_snd).sub ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst))
    have hL:Continuous L:=continuous_fst.prodMk (continuous_pi (fun _=>(continuous_apply _).comp continuous_snd))
    have hR:Continuous R:=continuous_fst.prodMk (continuous_pi (fun _=>(continuous_apply _).comp continuous_snd))
    have he:jointAccessible (n+1) e=(A∩L ⁻¹' jointAccessible n e)∪(B∩R ⁻¹' jointAccessible n e):=by
      ext z
      simp [jointAccessible,indexedAccessible_succ,A,B,L,R,edgeArc]
    rw [he]
    exact (hA.inter (ih.preimage hL)).union (hB.inter (ih.preimage hR))

def physicalAccessible {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (e:ℝ):
    Set (ℝ×(Fin d→ℝ)) :=
  {z | phaseLinearMap a ξ z.1 z.2∈indexedAccessible n e z.1}

theorem phaseLinearMap_joint_continuous {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ):
    Continuous (fun z:ℝ×(Fin d→ℝ)=>phaseLinearMap a ξ z.1 z.2):=by
  apply continuous_pi
  intro v
  exact (AddCircle.continuous_mk' (1:ℝ)).comp
    ((continuous_const.mul continuous_fst).add (continuous_finsetSum _ fun j _=>
      continuous_const.mul ((continuous_apply j).comp continuous_snd)))

theorem physicalAccessible_open {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (e:ℝ):
    IsOpen (physicalAccessible a ξ e):=
  (jointAccessible_open n e).preimage (continuous_fst.prodMk (phaseLinearMap_joint_continuous a ξ))

def physicalWindow {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) (J:Set ℝ):Set (ℝ×(Fin d→ℝ)):=
  (J ×ˢ actualBox d R) ∩ physicalAccessible a ξ e

lemma actualBox_open (d:ℕ) (R:ℝ):IsOpen (actualBox d R):=
  isOpen_set_pi finite_univ (fun _ _=>isOpen_Ioo)

theorem physicalWindow_open {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) {J:Set ℝ} (hJ:IsOpen J):IsOpen (physicalWindow a ξ e R J):=
  (hJ.prod (actualBox_open d R)).inter (physicalAccessible_open a ξ e)

def normalizedWindowMass {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) (J:Set ℝ):ℝ:=
  ((volume.restrict J).prod (boxLaw d R)).real (physicalAccessible a ξ e)

def sectionSurvival {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R x:ℝ):ℝ:=(phasePush a ξ x R).toMeasure.real (indexedAccessible n e x)

lemma sectionSurvival_eq {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R x:ℝ):
    sectionSurvival a ξ e R x=(boxLaw d R).real ((fun y=>(x,y)) ⁻¹' physicalAccessible a ξ e):=by
  unfold sectionSurvival
  simp only [measureReal_def,phasePush,ProbabilityMeasure.toMeasure]
  rw [Measure.map_apply (phaseLinearMap_continuous a ξ x).measurable
    (indexedAccessible_open n e x).measurableSet]
  rfl

lemma sectionSurvival_measurable {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ):Measurable (sectionSurvival a ξ e R):=by
  change Measurable (fun x=>sectionSurvival a ξ e R x)
  simp_rw [sectionSurvival_eq,measureReal_def]
  exact (measurable_measure_prodMk_left (ν:=boxLaw d R) (physicalAccessible_open a ξ e).measurableSet).ennreal_toReal

lemma sectionSurvival_unit {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R x:ℝ):0≤ sectionSurvival a ξ e R x ∧ sectionSurvival a ξ e R x≤1:=by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  unfold sectionSurvival
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)

theorem normalizedWindowMass_integral {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) (J:Set ℝ):
    normalizedWindowMass a ξ e R J=∫ x in J,sectionSurvival a ξ e R x:=by
  unfold normalizedWindowMass
  simp_rw [sectionSurvival_eq,measureReal_def]
  rw [Measure.prod_apply (physicalAccessible_open a ξ e).measurableSet]
  rw [integral_toReal]
  · exact (measurable_measure_prodMk_left (ν:=boxLaw d R) (physicalAccessible_open a ξ e).measurableSet).aemeasurable
  · exact ae_of_all _ fun x=>measure_lt_top _ _

theorem normalizedWindowMass_volume {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e:ℝ) {R:ℝ} (hR:0<R) (J:Set ℝ):
    normalizedWindowMass a ξ e R J=
      volume.real (physicalWindow a ξ e R J)/volume.real (actualBox d R):=by
  unfold normalizedWindowMass
  rw [actualBoxLaw_eq hR,Measure.prod_smul_right,Measure.prod_restrict,measureReal_def,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (physicalAccessible_open a ξ e).measurableSet]
  change ((volume (actualBox d R))⁻¹*volume (physicalAccessible a ξ e∩(J×ˢ actualBox d R))).toReal=_
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,inter_comm,←physicalWindow,←measureReal_def,
    ←measureReal_def,div_eq_mul_inv,mul_comm]

theorem actual_window_mass_tendsto {d n:ℕ}
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (hξ:Nonresonant ξ)
    (e:ℝ) (J:Set ℝ) (hJ:volume J≠⊤):
    Tendsto (fun R=>normalizedWindowMass a ξ e R J) atTop
      (𝓝 (∫ x in J,survivalProb e x n)):=by
  simp_rw [normalizedWindowMass_integral]
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>1)
  · exact Eventually.of_forall (fun R=>(sectionSurvival_measurable a ξ e R).aestronglyMeasurable)
  · exact Eventually.of_forall (fun R=>ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sectionSurvival_unit a ξ e R x).1]
      exact (sectionSurvival_unit a ξ e R x).2)
  · exact integrableOn_const hJ
  · exact ae_of_all _ fun x=>actual_accessible_equidistribution a ξ hξ e x

end
end Directional

end

/-! ## Directional.WindowGain -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Bornology
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1600000

def lateWindow {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (R C:ℝ):Set (ℝ×(Fin d→ℝ)):=
  physicalWindow a ξ 0 (R+C) (Ioo (1/4) (3/8))

def earlyWindow {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (R:ℝ):Set (ℝ×(Fin d→ℝ)):=
  physicalWindow a ξ (arcMargin n) R (Ioo 0 (1/16))

lemma actualBox_real_volume {d:ℕ} {R:ℝ} (hR:0<R):
    volume.real (actualBox d R)=(2*R)^d:=by
  rw [measureReal_def,actualBox_volume hR,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]

lemma box_real_pos {d:ℕ} {R:ℝ} (hR:0<R):0<volume.real (actualBox d R):=by
  rw [actualBox_real_volume hR]
  positivity

lemma box_ratio_eventually (d:ℕ) {C:ℝ} (hC:0≤ C):
    ∀ᶠ R:ℝ in atTop,volume.real (actualBox d (R+C))≤2*volume.real (actualBox d R):=by
  have hInv:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have hCR:Tendsto (fun R:ℝ=>C/R) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul C
  have hpow:Tendsto (fun R:ℝ=>(1+C/R)^d) atTop (𝓝 1):=by
    have H:Tendsto (fun R:ℝ=>1+C/R) atTop (𝓝 1):=by simpa using tendsto_const_nhds.add hCR
    simpa using H.pow d
  filter_upwards [hpow.eventually_le_const (by norm_num : (1:ℝ)<2),eventually_gt_atTop (0:ℝ)] with R hRpow hR
  rw [actualBox_real_volume (add_pos_of_pos_of_nonneg hR hC),actualBox_real_volume hR]
  apply (div_le_iff₀ (by positivity :0<(2*R)^d)).mp
  rwa [←div_pow,show (2*(R+C))/(2*R)=1+C/R by field_simp [hR.ne'] <;> ring]

lemma physicalWindow_bounded {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) {J:Set ℝ} (hJ:IsBounded J):IsBounded (physicalWindow a ξ e R J):=by
  have hQ:IsBounded (actualBox d R):=isBounded_pi.mpr (Or.inr fun _=>(isCompact_Icc.isBounded.subset Ioo_subset_Icc_self))
  exact (hJ.prod hQ).subset inter_subset_left

/-- Genuine physical open windows with the public logarithmic volume
gain, from actual normalized cube probabilities and dominated
convergence. Direction transport is still a subsequent geometric step. -/
theorem actual_physical_window_gain {d n:ℕ} (hn:2≤ n)
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (hξ:Nonresonant ξ)
    {C:ℝ} (hC:0≤ C):
    ∃ R:ℝ,0<R ∧ 0<volume.real (lateWindow a ξ R C) ∧
      (Real.log (n+1:ℝ))/128≤ volume.real (earlyWindow a ξ R)/volume.real (lateWindow a ξ R C) ∧
      IsOpen (lateWindow a ξ R C) ∧ IsOpen (earlyWindow a ξ R) ∧
      IsBounded (lateWindow a ξ R C) ∧ IsBounded (earlyWindow a ξ R) := by
  have hL:=actual_late_mass n
  have hF:=actual_early_mass hn
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hFp:0<earlyMass n:=lt_of_lt_of_le (div_pos (Real.log_pos (by linarith)) (by positivity)) hF
  have hEt:Tendsto (fun R=>normalizedWindowMass a ξ 0 R (Ioo (1/4) (3/8))) atTop (𝓝 (lateMass n)):=
    actual_window_mass_tendsto a ξ hξ 0 _ (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  have hshift:Tendsto (fun R:ℝ=>R+C) atTop atTop:=by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b-C)] with R hR using (by linarith : b≤ R+C)
  have hEt':Tendsto (fun R=>normalizedWindowMass a ξ 0 (R+C) (Ioo (1/4) (3/8))) atTop (𝓝 (lateMass n)):=
    hEt.comp hshift
  have hFt:Tendsto (fun R=>normalizedWindowMass a ξ (arcMargin n) R (Ioo 0 (1/16)))
      atTop (𝓝 (earlyMass n)):=
    actual_window_mass_tendsto a ξ hξ _ _ (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  have hEl:=hEt'.eventually_const_lt (show lateMass n/2<lateMass n by linarith [hL.1])
  have hEu:=hEt'.eventually_le_const (show lateMass n<2*lateMass n by linarith [hL.1])
  have hFl:=hFt.eventually_const_lt (show earlyMass n/2<earlyMass n by linarith [hFp])
  obtain ⟨R,⟨⟨⟨⟨hR,hREl⟩,hREu⟩,hRFl⟩,hQ⟩⟩:=
    (((((eventually_gt_atTop (0:ℝ)).and hEl).and hEu).and hFl).and (box_ratio_eventually d hC)).exists
  let E:=volume.real (lateWindow a ξ R C)
  let F:=volume.real (earlyWindow a ξ R)
  let Q:=volume.real (actualBox d R)
  let Q':=volume.real (actualBox d (R+C))
  have hQp:0<Q:=box_real_pos hR
  have hQ'p:0<Q':=box_real_pos (add_pos_of_pos_of_nonneg hR hC)
  rw [normalizedWindowMass_volume a ξ 0 (add_pos_of_pos_of_nonneg hR hC)] at hREl hREu
  rw [normalizedWindowMass_volume a ξ (arcMargin n) hR] at hRFl
  change lateMass n/2 < E/Q' at hREl
  change E/Q'≤2*lateMass n at hREu
  change earlyMass n/2<F/Q at hRFl
  have hEp:0<E:=by
    have H:0<E/Q':=lt_trans (div_pos hL.1 (by norm_num : (0:ℝ)<2)) hREl
    exact (div_pos_iff.mp H).elim (fun h=>h.1) (fun h=>False.elim ((not_lt_of_ge hQ'p.le) h.2))
  have hE:E≤4*lateMass n*Q:=by
    have H: E≤2*lateMass n*Q':=(div_le_iff₀ hQ'p).mp hREu
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left hQ (show 0≤2*lateMass n by linarith [hL.1])])
  have hFQ:earlyMass n/2*Q≤ F:=((lt_div_iff₀ hQp).mp hRFl).le
  have hratio:earlyMass n/(8*lateMass n)≤ F/E:=by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hL.1:0<8*lateMass n) hEp).mpr
    calc earlyMass n*E≤ earlyMass n*(4*lateMass n*Q):=mul_le_mul_of_nonneg_left hE hFp.le
         _=(8*lateMass n)*(earlyMass n/2*Q):=by ring
         _≤ F*(8*lateMass n):=by rw [mul_comm F];exact mul_le_mul_of_nonneg_left hFQ ((mul_pos (by norm_num) hL.1:0<8*lateMass n).le)
  refine ⟨R,hR,hEp,(actual_survival_mass_gain hn).2.trans hratio,?_,?_,?_,?_⟩
  · exact physicalWindow_open _ _ _ _ isOpen_Ioo
  · exact physicalWindow_open _ _ _ _ isOpen_Ioo
  · exact physicalWindow_bounded _ _ _ _ (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  · exact physicalWindow_bounded _ _ _ _ (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
end
end Directional

end

/-! ## Directional.PathMotion -/

@[expose] public section
namespace Directional
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩

def LeafIndex : ℕ→Type
  | 0=>Unit
  | n+1=>Bool×LeafIndex n

instance leafFintype : (n:ℕ)→Fintype (LeafIndex n)
  | 0=>inferInstanceAs (Fintype Unit)
  | n+1=>by
    letI:=leafFintype n
    exact inferInstanceAs (Fintype (Bool×LeafIndex n))

lemma leafIndex_card (n:ℕ):Fintype.card (LeafIndex n)=2^n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change Fintype.card (Bool×LeafIndex n)=_
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ,mul_comm]

def bitValue (b:Bool):ℝ:=if b then 1 else 0

def childMap {n:ℕ} {X:Type*} (U:NodeIndex (n+1)→X) (b:Bool):NodeIndex n→X :=
  fun i=>U (some (if b then Sum.inr i else Sum.inl i))

def pathAccessible : (n:ℕ)→ℝ→ℝ→IndexedPhase n→LeafIndex n→Prop
  | 0,_,_,_,_=>True
  | n+1,e,x,U,s=>U none∈edgeArc e x s.1 ∧ pathAccessible n e x (childMap U s.1) s.2

theorem actual_path_exists (n:ℕ) (e x:ℝ) (U:IndexedPhase n):
    U∈indexedAccessible n e x ↔ ∃ s:LeafIndex n,pathAccessible n e x U s:=by
  induction n with
  | zero=>rw [indexedAccessible_zero];exact ⟨fun _=>⟨(),trivial⟩,fun _=>mem_univ _⟩
  | succ n ih=>
    rw [indexedAccessible_succ]
    constructor
    · rintro (⟨hA,hC⟩|⟨hB,hD⟩)
      · obtain ⟨s,hs⟩:=(ih _).mp hC
        exact ⟨(false,s),hA,hs⟩
      · obtain ⟨s,hs⟩:=(ih _).mp hD
        exact ⟨(true,s),hB,hs⟩
    · rintro ⟨⟨b,s⟩,h⟩
      cases b
      · exact Or.inl ⟨h.1,(ih _).mpr ⟨s,h.2⟩⟩
      · exact Or.inr ⟨h.1,(ih _).mpr ⟨s,h.2⟩⟩

def pathSpeed : (n:ℕ)→ℝ→(NodeIndex n→ℝ)→LeafIndex n→Prop
  | 0,_,_,_=>True
  | n+1,e,f,s=>|f none-bitValue s.1|≤ e ∧ pathSpeed n e (childMap f s.1) s.2

def phaseSpeed {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (w:Fin d→ℝ) : I→ℝ :=
    fun v=>a v+∑ j,ξ v j*w j

lemma edgeArc_residual (e x:ℝ) (b:Bool) (U:Phase):
    U∈edgeArc e x b↔
    U-((bitValue b*x:ℝ):Phase)∈phaseArc (bitValue b/2+e) (bitValue b/2+1/2-e):=by
  cases b <;> simp [edgeArc,bitValue,AddCircle.coe_zero] <;> norm_num

lemma phaseArc_margin {e i δ:ℝ} (hδ:|δ|≤ e) {u:Phase}
    (hu:u∈phaseArc (i+e) (i+1/2-e)):
    u+(δ:Phase)∈phaseArc i (i+1/2):=by
  obtain ⟨r,hr,rfl⟩:=hu
  have h := abs_le.mp hδ
  exact ⟨r+δ,⟨by linarith [hr.1],by linarith [hr.2]⟩,AddCircle.coe_add (1:ℝ) r δ⟩

lemma actual_edge_motion {d:ℕ} {I:Type*} [Fintype I]
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (w y:Fin d→ℝ) (v:I) (b:Bool)
    {e x x':ℝ} (he:0≤ e) (hx:|x'-x|≤1)
    (hs:|phaseSpeed a ξ w v-bitValue b|≤ e)
    (hu:phaseLinearMap a ξ x y v∈edgeArc e x b):
    phaseLinearMap a ξ x' (y+(x'-x)•w) v∈edgeArc 0 x' b:=by
  rw [edgeArc_residual] at hu ⊢
  let δ:ℝ:=(x'-x)*(phaseSpeed a ξ w v-bitValue b)
  have hd:|δ|≤ e:=by
    unfold δ
    rw [abs_mul]
    exact (mul_le_mul hx hs (abs_nonneg _) (by norm_num)).trans_eq (one_mul e)
  have hmove:
      phaseLinearMap a ξ x' (y+(x'-x)•w) v-((bitValue b*x':ℝ):Phase)=
      (phaseLinearMap a ξ x y v-((bitValue b*x:ℝ):Phase))+(δ:Phase):=by
    unfold phaseLinearMap δ phaseSpeed
    rw [←AddCircle.coe_sub,←AddCircle.coe_sub,←AddCircle.coe_add]
    congr 1
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
    have H:(∑ j,ξ v j*((x'-x)*w j))=(x'-x)*∑ j,ξ v j*w j:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [H]
    ring
  rw [hmove]
  simpa only [add_zero,sub_zero] using phaseArc_margin (i:=bitValue b/2) hd hu

theorem actual_path_motion {d:ℕ} (n:ℕ)
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (w y:Fin d→ℝ)
    (s:LeafIndex n) {e x x':ℝ} (he:0≤ e) (hx:|x'-x|≤1)
    (hs:pathSpeed n e (phaseSpeed a ξ w) s)
    (hp:pathAccessible n e x (phaseLinearMap a ξ x y) s):
    pathAccessible n 0 x' (phaseLinearMap a ξ x' (y+(x'-x)•w)) s:=by
  induction n with
  | zero=>trivial
  | succ n ih=>
    obtain ⟨b,s⟩:=s
    refine ⟨actual_edge_motion a ξ w y none b he hx hs.1 hp.1,?_⟩
    exact ih (childMap a b) (childMap ξ b) s hs.2 hp.2

end
end Directional

end

/-! ## Directional.TreeChartData -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

section General
variable {V:Type*} [AddCommGroup V] [Module ℝ V]

def leafAt : {n:ℕ}→FullTree V n→LeafIndex n→V
  | _,.leaf u,_=>u
  | _,.fork _ a b,s=>if s.1 then leafAt b s.2 else leafAt a s.2

def formAt : {n:ℕ}→FullTree V n→NodeIndex n→Form V
  | _,.leaf _,i=>Empty.elim i
  | _,.fork l a b,i=>match i with
    | none=>l
    | some (Sum.inl j)=>formAt a j
    | some (Sum.inr j)=>formAt b j

theorem valid_leaf_eligible {h:Form V} {η:ℝ} {n:ℕ} {S:Set V} {t:FullTree V n}
    (ht:t.Valid h η S) (s:LeafIndex n):
    leafAt t s∈S ∧ h (leafAt t s)≠0:=by
  induction t generalizing S with
  | leaf u=>exact ht
  | fork l a b ihA ihB=>
    obtain ⟨i,s⟩:=s
    cases i
    · have H:=ihA ht.1 s
      exact ⟨H.1.1,H.2⟩
    · have H:=ihB ht.2 s
      exact ⟨H.1.1,H.2⟩

theorem valid_leaf_pathSpeed {h:Form V} {η:ℝ} {n:ℕ} {S:Set V} {t:FullTree V n}
    (ht:t.Valid h η S) (s:LeafIndex n):
    pathSpeed n η (fun v=>formAt t v (normalizeChart h (leafAt t s))) s:=by
  induction t generalizing S with
  | leaf u=>trivial
  | fork l a b ihA ihB=>
    obtain ⟨i,s⟩:=s
    cases i
    · have H:=valid_leaf_eligible ht.1 s
      refine ⟨?_,ihA ht.1 s⟩
      change |l (normalizeChart h (leafAt a s))-bitValue false|≤η
      rw [show l (normalizeChart h (leafAt a s))=l (leafAt a s)/h (leafAt a s) by
        simp [normalizeChart,div_eq_mul_inv,mul_comm]]
      exact H.1.2.2
    · have H:=valid_leaf_eligible ht.2 s
      refine ⟨?_,ihB ht.2 s⟩
      change |l (normalizeChart h (leafAt b s))-bitValue true|≤η
      rw [show l (normalizeChart h (leafAt b s))=l (leafAt b s)/h (leafAt b s) by
        simp [normalizeChart,div_eq_mul_inv,mul_comm]]
      exact H.1.2.2

end General

section Coordinate
variable {V:Type*} [AddCommGroup V] [Module ℝ V]

/-- Actual linear chart splitting a nonzero denominator, with no bound
on its condition number. -/
def chartSplit (h:Form V) (u0:V) (hu0:h u0=1):V≃ₗ[ℝ] ℝ×LinearMap.ker h where
  toFun u := (h u,⟨u-h u•u0,by rw [LinearMap.mem_ker,map_sub,map_smul,hu0,smul_eq_mul,mul_one,sub_self]⟩)
  invFun z := z.1•u0+z.2.val
  map_add' u v := by
    ext
    · simp
    · simp [map_add,add_smul,sub_eq_add_neg]
      abel
  map_smul' a u:=by
    ext
    · simp [map_smul,smul_eq_mul]
    · simp [map_smul,smul_sub,smul_smul]
  left_inv u:=by dsimp;abel
  right_inv z:=by
    have hz:h z.2.val=0:=z.2.property
    ext
    · simp [hz,hu0]
    · simp [hz,hu0]

lemma chartSplit_fst (h:Form V) (u0:V) (hu0:h u0=1) (u:V):
    (chartSplit h u0 hu0 u).1=h u:=rfl

def chartCoordinates {D:ℕ} (h:Form (EVec D)) (u0:EVec D) (hu0:h u0=1):
    EVec D ≃ₗ[ℝ] ℝ×(Fin (D-1)→ℝ):=by
  let T:=chartSplit h u0 hu0
  have hdim:=LinearEquiv.finrank_eq T
  rw [finrank_euclideanSpace_fin,Module.finrank_prod,Module.finrank_self] at hdim
  have hk:Module.finrank ℝ (LinearMap.ker h)=Module.finrank ℝ (Fin (D-1)→ℝ):=by
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  exact T.trans (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.ofFinrankEq _ _ hk))

lemma chartCoordinates_fst {D:ℕ} (h:Form (EVec D)) (u0:EVec D) (hu0:h u0=1) (u:EVec D):
    (chartCoordinates h u0 hu0 u).1=h u:=rfl

lemma chartCoordinates_chart {D:ℕ} (h:Form (EVec D)) (u0:EVec D) (hu0:h u0=1)
    {u:EVec D} (hu:h u≠0):
    (chartCoordinates h u0 hu0 (normalizeChart h u)).1=1:=by
  rw [chartCoordinates_fst,normalizeChart_h h hu]

end Coordinate

section LinearDecompose
def timeCoeff {d:ℕ} (l:Form (ℝ×(Fin d→ℝ))):ℝ := l (1,0)
def coordinateUnit {d:ℕ} (j:Fin d):Fin d→ℝ := fun i=>if i=j then 1 else 0
def transverseCoeff {d:ℕ} (l:Form (ℝ×(Fin d→ℝ))):Fin d→ℝ :=
    fun j=>l (0,coordinateUnit j)

lemma transverse_decomp {d:ℕ} (y:Fin d→ℝ):
    (∑ j,y j•coordinateUnit j)=y:=by
  classical
  ext k
  simp [coordinateUnit,Finset.sum_ite_eq']

theorem linear_decompose {d:ℕ} (l:Form (ℝ×(Fin d→ℝ))) (x:ℝ) (y:Fin d→ℝ):
    l (x,y)=timeCoeff l*x+∑ j,transverseCoeff l j*y j:=by
  have h:(x,y)=x•((1:ℝ),(0:Fin d→ℝ))+∑ j,y j•((0:ℝ),coordinateUnit j):=by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_mk,smul_zero,zero_add,Prod.snd_sum]
      exact (transverse_decomp y).symm
  rw [h,map_add,map_sum]
  simp only [map_smul,smul_eq_mul,timeCoeff,transverseCoeff,mul_comm]
end LinearDecompose

section TreeCoordinate
variable {D n:ℕ} {h:Form (EVec D)} {η:ℝ} {S:Set (EVec D)}
variable (t:FullTree (EVec D) n) (T:EVec D≃ₗ[ℝ] ℝ×(Fin (D-1)→ℝ))

def leafVelocity (h:Form (EVec D)) (s:LeafIndex n):Fin (D-1)→ℝ := (T (normalizeChart h (leafAt t s))).2

def transportedForm (v:NodeIndex n):Form (ℝ×(Fin (D-1)→ℝ)) :=
    (formAt t v).comp T.symm.toLinearMap

/-- Every transported normalized tree leaf obeys the exact original
ancestor tests using common time speed one. -/
theorem chart_tree_speeds (ht:t.Valid h η S) (hT:∀ u,(T u).1=h u) (s:LeafIndex n):
    pathSpeed n η (phaseSpeed (fun v=>timeCoeff (transportedForm t T v))
      (fun v=>transverseCoeff (transportedForm t T v)) (leafVelocity t T h s)) s:=by
  have hne: h (leafAt t s)≠0:=(valid_leaf_eligible ht s).2
  have hf:(T (normalizeChart h (leafAt t s))).1=1:=by rw [hT,normalizeChart_h h hne]
  have hp:=valid_leaf_pathSpeed ht s
  have he:phaseSpeed (fun v=>timeCoeff (transportedForm t T v))
      (fun v=>transverseCoeff (transportedForm t T v)) (leafVelocity t T h s)=
      (fun v=>formAt t v (normalizeChart h (leafAt t s))):=by
    funext v
    have hz:T (normalizeChart h (leafAt t s))=(1,leafVelocity t T h s):=Prod.ext hf rfl
    unfold phaseSpeed
    dsimp only
    rw [←mul_one (timeCoeff _),←linear_decompose,←hz]
    simp [transportedForm]
  rw [he]
  exact hp
end TreeCoordinate

end
end Directional

end

/-! ## Directional.PhysicalSegments -/

@[expose] public section
namespace Directional
open Set MeasureTheory Filter Bornology
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1600000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩

lemma pathSpeed_perturb {n:ℕ} {e θ:ℝ} {f g:NodeIndex n→ℝ} {s:LeafIndex n}
    (hf:pathSpeed n e f s) (hg:∀ v,|g v-f v|≤θ):
    pathSpeed n (e+θ) g s:=by
  induction n with
  | zero=>trivial
  | succ n ih=>
    obtain ⟨b,s⟩:=s
    refine ⟨?_,ih hf.2 (fun i=>hg _)⟩
    change |g none-bitValue b|≤ e+θ
    rw [show g none-bitValue b=(g none-f none)+(f none-bitValue b) by ring]
    exact (abs_add_le _ _).trans (by linarith [hg none,hf.1])

lemma pathSpeed_mono {n:ℕ} {e θ:ℝ} {f:NodeIndex n→ℝ} {s:LeafIndex n}
    (hf:pathSpeed n e f s) (h: e≤θ):pathSpeed n θ f s:=by
  induction n with
  | zero=>trivial
  | succ n ih=>exact ⟨hf.1.trans h,ih hf.2⟩

def velocityBound {d n:ℕ} (w:LeafIndex n→Fin d→ℝ):ℝ :=
  1+∑ s,∑ j,|w s j|

lemma velocityBound_pos {d n:ℕ} (w:LeafIndex n→Fin d→ℝ):0<velocityBound w:=by
  unfold velocityBound;positivity

lemma velocity_sum_lt_bound {d n:ℕ} (w:LeafIndex n→Fin d→ℝ) (s:LeafIndex n):
    ∑ j,|w s j|<velocityBound w:=by
  unfold velocityBound
  have H:∑ j,|w s j|≤∑ t,∑ j,|w t j|:=
    Finset.single_le_sum (f:=fun t:LeafIndex n=>∑ j:Fin d,|w t j|) (fun t _=>Finset.sum_nonneg fun j _=>abs_nonneg _) (Finset.mem_univ s)
  linarith

lemma velocity_coord_lt_bound {d n:ℕ} (w:LeafIndex n→Fin d→ℝ) (s:LeafIndex n) (j:Fin d):
    |w s j|<velocityBound w:=
  (Finset.single_le_sum (fun _ _=>abs_nonneg _) (Finset.mem_univ j)).trans_lt (velocity_sum_lt_bound w s)

theorem actual_perturb_tree_speeds {d n:ℕ} (hd:0<d) {e:ℝ} (he:0<e)
    (a:NodeIndex n→ℝ) (ξ0:NodeIndex n→Fin d→ℝ) (w:LeafIndex n→Fin d→ℝ)
    (hs:∀ s,pathSpeed n e (phaseSpeed a ξ0 (w s)) s):
    ∃ ξ:NodeIndex n→Fin d→ℝ,Nonresonant ξ ∧
      ∀ s,pathSpeed n (2*e) (phaseSpeed a ξ (w s)) s:=by
  let C:=velocityBound w
  let δ:=e/C
  have hCp:0<C:=velocityBound_pos w
  have hδ:0<δ:=div_pos he hCp
  obtain ⟨ξ,hξ,hres⟩:=actual_nonresonance_perturbation hd ξ0 hδ
  refine ⟨ξ,hres,fun s=>?_⟩
  have hcoord (v:NodeIndex n) (j:Fin d):|ξ v j-ξ0 v j|≤δ:=by
    have h:= (norm_le_pi_norm (ξ v-ξ0 v) j).trans (norm_le_pi_norm (ξ-ξ0) v)
    change ‖ξ v j-ξ0 v j‖≤‖ξ-ξ0‖ at h
    rw [Real.norm_eq_abs,←dist_eq_norm] at h
    exact h.trans hξ.le
  have hspeed (v:NodeIndex n):|phaseSpeed a ξ (w s) v-phaseSpeed a ξ0 (w s) v|≤ e:=by
    rw [show phaseSpeed a ξ (w s) v-phaseSpeed a ξ0 (w s) v=∑ j,(ξ v j-ξ0 v j)*w s j by
      unfold phaseSpeed; simp_rw [sub_mul,Finset.sum_sub_distrib];ring]
    calc
      _≤∑ j,|(ξ v j-ξ0 v j)*w s j|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ j,δ*|w s j|:=Finset.sum_le_sum (fun j _=>by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hcoord v j) (abs_nonneg _))
      _=δ*∑ j,|w s j|:=by rw [Finset.mul_sum]
      _≤δ*C:=mul_le_mul_of_nonneg_left (velocity_sum_lt_bound w s).le hδ.le
      _=e:=by dsimp [δ];field_simp [hCp.ne']
  simpa only [two_mul] using pathSpeed_perturb (hs s) hspeed

section Segments
variable {X:Type*} [AddCommGroup X] [Module ℝ X]

/-- The entire closed segment with midpoint c and displacement v. -/
def centeredSegment (c v:X):Set X :=
  (fun t:ℝ=>c+t•v) '' Icc (-1/2) (1/2)

end Segments

def chartDisplacement {d n:ℕ} (w:LeafIndex n→Fin d→ℝ) (s:LeafIndex n):ℝ×(Fin d→ℝ) :=
    (1/16,(1/16:ℝ)•w s)

def chartMidpoint {d n:ℕ} (w:LeafIndex n→Fin d→ℝ) (z:ℝ×(Fin d→ℝ)) (s:LeafIndex n):
    ℝ×(Fin d→ℝ) :=
    (10/32,z.2+(10/32-z.1)•w s)

theorem actual_segment_preservation {d n:ℕ} {R:ℝ} (hR:0<R)
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (w:LeafIndex n→Fin d→ℝ)
    (hs:∀ s,pathSpeed n (arcMargin n) (phaseSpeed a ξ (w s)) s)
    {z:ℝ×(Fin d→ℝ)} (hz:z∈earlyWindow a ξ R):
    ∃ s:LeafIndex n,
      centeredSegment (chartMidpoint w z s) (chartDisplacement w s)⊆
        lateWindow a ξ R (velocityBound w) ∧
      ∃ t:ℝ,|t|<6 ∧ z=chartMidpoint w z s+t•chartDisplacement w s:=by
  have hx:z.1∈Ioo (0:ℝ) (1/16):=hz.1.1
  have hy:z.2∈actualBox d R:=hz.1.2
  have hp:phaseLinearMap a ξ z.1 z.2∈indexedAccessible n (arcMargin n) z.1:=hz.2
  obtain ⟨s,hp⟩:=(actual_path_exists _ _ _ _).mp hp
  refine ⟨s,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    let x':ℝ:=10/32+t/16
    have hxt:x'∈Icc (9/32:ℝ) (11/32):=⟨by dsimp [x'];linarith [ht.1],by dsimp [x'];linarith [ht.2]⟩
    have hxl : (9/32:ℝ)≤ x' := hxt.1
    have hxu : x'≤(11/32:ℝ) := hxt.2
    have hz0 : 0<z.1 := hx.1
    have hz1 : z.1<(1/16:ℝ) := hx.2
    have hdif:|x'-z.1|≤1:=abs_le.mpr ⟨(show (-1:ℝ)≤9/32-1/16 by norm_num).trans (sub_le_sub hxl hz1.le),
      (sub_le_sub hxu hz0.le).trans (by norm_num)⟩
    have heq:chartMidpoint w z s+t•chartDisplacement w s=(x',z.2+(x'-z.1)•w s):=by
      apply Prod.ext
      · dsimp [chartMidpoint,chartDisplacement,x'];ring
      · ext j
        dsimp [chartMidpoint,chartDisplacement,x']
        ring
    change chartMidpoint w z s+t•chartDisplacement w s∈lateWindow a ξ R (velocityBound w)
    rw [heq]
    refine ⟨⟨⟨(show (1/4:ℝ)<9/32 by norm_num).trans_le hxl,hxu.trans_lt (by norm_num)⟩,?_⟩,?_⟩
    · intro j hj
      have hY:z.2 j∈cube1D R:=hy j (mem_univ j)
      have hya:|z.2 j|<R:=abs_lt.mpr hY
      have hwa:|(x'-z.1)*w s j|<velocityBound w:=by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hdif (abs_nonneg _)).trans_lt
          (by simpa using velocity_coord_lt_bound w s j)
      change z.2 j+(x'-z.1)*w s j∈cube1D (R+velocityBound w)
      exact abs_lt.mp ((abs_add_le _ _).trans_lt (add_lt_add hya hwa))
    · exact (actual_path_exists _ _ _ _).mpr ⟨s,
        actual_path_motion n a ξ (w s) z.2 s (arcMargin_nonneg n) hdif (hs s) hp⟩
  · refine ⟨16*(z.1-10/32),abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
    apply Prod.ext
    · dsimp [chartMidpoint,chartDisplacement];ring
    · ext j
      dsimp [chartMidpoint,chartDisplacement]
      ring

end
end Directional

end

/-! ## Directional.CircularTube -/

@[expose] public section
namespace Directional
open MeasureTheory Set Metric Bornology
open scoped InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def axialParam (v x:V):ℝ := ⟪v,x⟫_ℝ/‖v‖^2
def transversePart (v x:V):V := x-axialParam v x•v

lemma axialParam_continuous (v:V):Continuous (axialParam v):=by
  unfold axialParam
  fun_prop
lemma transversePart_continuous (v:V):Continuous (transversePart v):=
  continuous_id.sub ((axialParam_continuous v).smul continuous_const)

lemma axialParam_smul_self {v:V} (hv:v≠0) (t:ℝ):
    axialParam v (t•v)=t:=by
  have hn:‖v‖^2≠0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  unfold axialParam
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ hn]

lemma transversePart_smul_self {v:V} (hv:v≠0) (t:ℝ):
    transversePart v (t•v)=0:=by
  rw [transversePart,axialParam_smul_self hv,sub_self]

/-- Actual circular cylinder with original displacement v, length ‖v‖,
radius r, and length-only dilation A. -/
def circularTube (c v:V) (r A:ℝ):Set V :=
  {x | |axialParam v (x-c)|≤ A/2 ∧ ‖transversePart v (x-c)‖≤ r}

def strictTube (c v:V) (r A:ℝ):Set V :=
  {x | |axialParam v (x-c)|<A/2 ∧ ‖transversePart v (x-c)‖<r}

lemma circularTube_closed (c v:V) (r A:ℝ):IsClosed (circularTube c v r A):=
  (isClosed_le ((axialParam_continuous v).comp (continuous_id.sub continuous_const)).abs continuous_const).inter
    (isClosed_le ((transversePart_continuous v).comp (continuous_id.sub continuous_const)).norm continuous_const)

lemma strictTube_open (c v:V) (r A:ℝ):IsOpen (strictTube c v r A):=
  (isOpen_lt ((axialParam_continuous v).comp (continuous_id.sub continuous_const)).abs continuous_const).inter
    (isOpen_lt ((transversePart_continuous v).comp (continuous_id.sub continuous_const)).norm continuous_const)

lemma strictTube_subset (c v:V) (r A:ℝ):strictTube c v r A⊆circularTube c v r A:=
  fun _ hx=>⟨hx.1.le,hx.2.le⟩

lemma centeredSegment_compact (c v:V):IsCompact (centeredSegment c v):=
  isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

lemma circularTube_subset_cthickening (c v:V) (r:ℝ):
    circularTube c v r 1⊆cthickening r (centeredSegment c v):=by
  intro x hx
  let t:=axialParam v (x-c)
  have hs:c+t•v∈centeredSegment c v:=⟨t,by apply Set.mem_Icc.mpr; simpa only [neg_div] using (abs_le.mp hx.1),rfl⟩
  apply mem_cthickening_of_dist_le x (c+t•v) r _ hs
  rw [dist_eq_norm,show x-(c+t•v)=transversePart v (x-c) by unfold transversePart t;abel]
  exact hx.2

lemma extended_segment_strict {c v:V} (hv:v≠0) {r A t:ℝ} (hr:0<r) (ht:|t|<A/2):
    c+t•v∈strictTube c v r A:=by
  change |axialParam v (c+t•v-c)|<A/2 ∧ ‖transversePart v (c+t•v-c)‖<r
  rw [add_sub_cancel_left,axialParam_smul_self hv,transversePart_smul_self hv,norm_zero]
  exact ⟨ht,hr⟩

lemma circularTube_bounded (c v:V) (r A:ℝ):IsBounded (circularTube c v r A):=by
  apply (show IsBounded (closedBall c (A/2*‖v‖+r)) from isBounded_closedBall).subset
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  let t:=axialParam v (x-c)
  have he:x-c=t•v+transversePart v (x-c):=by unfold transversePart t;abel
  have hn:=norm_add_le (t•v) (transversePart v (x-c))
  rw [norm_smul,Real.norm_eq_abs] at hn
  rw [he]
  exact hn.trans (add_le_add (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _)) hx.2)

def tubeUnitAxis (v:V):V:=‖v‖⁻¹•v
lemma tubeUnitAxis_norm {v:V} (hv:v≠0):‖tubeUnitAxis v‖=1:=by
  simp [tubeUnitAxis,norm_smul,Real.norm_eq_abs,abs_inv,norm_nonneg,abs_of_nonneg,
    norm_ne_zero_iff.mpr hv]

/-- This cylinder is exactly the Euclidean circular cylinder using its
true unit normal, not a box or an eccentric ellipsoid. -/
theorem circularTube_unit_equiv {c v:V} (hv:v≠0) (r A:ℝ):
    circularTube c v r A=
      {x | |⟪tubeUnitAxis v,x-c⟫_ℝ|≤ A*‖v‖/2 ∧
        ‖x-c-⟪tubeUnitAxis v,x-c⟫_ℝ•tubeUnitAxis v‖≤ r}:=by
  have hn:0<‖v‖:=norm_pos_iff.mpr hv
  ext x
  change (|axialParam v (x-c)|≤ A/2 ∧ ‖transversePart v (x-c)‖≤ r) ↔
    (|⟪tubeUnitAxis v,x-c⟫_ℝ|≤ A*‖v‖/2 ∧ ‖x-c-⟪tubeUnitAxis v,x-c⟫_ℝ•tubeUnitAxis v‖≤ r)
  have hinner:⟪tubeUnitAxis v,x-c⟫_ℝ=‖v‖*axialParam v (x-c):=by
    unfold tubeUnitAxis axialParam
    rw [real_inner_smul_left]
    field_simp [hn.ne'] <;> ring
  have hproj:⟪tubeUnitAxis v,x-c⟫_ℝ•tubeUnitAxis v=axialParam v (x-c)•v:=by
    rw [hinner,tubeUnitAxis,smul_smul,mul_comm ‖v‖,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]
  rw [hproj,←transversePart,hinner,abs_mul,abs_of_pos hn,
    show A*‖v‖/2=‖v‖*(A/2) by ring,mul_le_mul_iff_of_pos_left hn]

structure ActualTube (V:Type*) where
  center : V
  displacement : V
  radius : ℝ

def ActualTube.set (P:ActualTube V) (A:ℝ):Set V :=
  circularTube P.center P.displacement P.radius A

def ActualTube.admissible (P:ActualTube V) (δ:ℝ) : Prop :=
  1≤‖P.displacement‖ ∧ 0<P.radius ∧ P.radius≤δ ∧ P.radius≤‖P.displacement‖

lemma tube_exists_thickening {E:Set V} (hE:IsOpen E) {c v:V}
    (hseg:centeredSegment c v⊆E) (hv:1≤‖v‖) {δ:ℝ} (hδ:0<δ) :
    ∃ P:ActualTube V,P.center=c ∧ P.displacement=v ∧ P.admissible δ ∧ P.set 1⊆E:=by
  obtain ⟨ε,hε,he⟩:=(centeredSegment_compact c v).exists_cthickening_subset_open hE hseg
  let r:=min ε (min δ 1)/2
  have hr:0<r:=div_pos (lt_min hε (lt_min hδ one_pos)) (by norm_num)
  have hmin : 0 ≤ min ε (min δ 1):=by positivity
  have hle:r ≤ min ε (min δ 1):=by dsimp [r];linarith
  have hrε:r ≤ ε:=hle.trans (min_le_left _ _)
  have hrδ:r ≤ δ:=hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1:r ≤ 1:=hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨c,v,r⟩,rfl,rfl,⟨hv,hr,hrδ,hr1.trans hv⟩,?_⟩
  exact (circularTube_subset_cthickening c v r).trans ((cthickening_mono hrε _).trans he)

end
end Directional

end

/-! ## Directional.FiniteThickening -/

@[expose] public section
namespace Directional
open Set MeasureTheory Bornology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (μ:Measure V) [μ.IsAddHaarMeasure]

def tubeUnion (S:Finset (ActualTube V)) (A:ℝ):Set V :=
  ⋃ P∈S,P.set A

lemma tubeUnion_measurable (S:Finset (ActualTube V)) (A:ℝ):MeasurableSet (tubeUnion S A):=by
  classical
  unfold tubeUnion
  exact MeasurableSet.biUnion S.countable_toSet (fun P _=>
    (circularTube_closed P.center P.displacement P.radius A).measurableSet)

lemma tubeUnion_bounded (S:Finset (ActualTube V)) (A:ℝ):IsBounded (tubeUnion S A):=
  (isBounded_biUnion_finset S).mpr (fun P _=>circularTube_bounded P.center P.displacement P.radius A)

lemma actualTube_positive {P:ActualTube V} {δ:ℝ} (hP:P.admissible δ):
    0<μ.real (P.set 1):=by
  have hv:P.displacement≠0:=by intro h; have H:=hP.1;rw [h,norm_zero] at H;norm_num at H
  have hcore: (strictTube P.center P.displacement P.radius 1).Nonempty:=by
    refine ⟨P.center,?_⟩
    have H:=extended_segment_strict (c:=P.center) hv hP.2.1 (show |(0:ℝ)|<1/2 by norm_num)
    simpa using H
  have hμp:0<μ (strictTube P.center P.displacement P.radius 1):=
    (strictTube_open _ _ _ _).measure_pos μ hcore
  have hμP:0<μ (P.set 1):=hμp.trans_le (measure_mono (strictTube_subset _ _ _ _))
  exact ENNReal.toReal_pos hμP.ne' ((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne

lemma tubeUnion_positive {S:Finset (ActualTube V)} {δ:ℝ} (hne:S.Nonempty)
    (hS:∀ P∈S,P.admissible δ):0<μ.real (tubeUnion S 1):=by
  obtain ⟨P,hP⟩:=hne
  exact (actualTube_positive μ (hS P hP)).trans_le (measureReal_mono
    (show P.set 1⊆tubeUnion S 1 from fun _ hx=>mem_iUnion.mpr ⟨P,mem_iUnion.mpr ⟨hP,hx⟩⟩)
    ((tubeUnion_bounded S 1).measure_lt_top (μ:=μ)).ne)

lemma compact_fraction {F:Set V} (hF:IsOpen F) (hFb:IsBounded F) (hFp:0<μ.real F)
    {γ:ℝ} (hγ:0<γ) (hγ1:γ<1):
    ∃ K:Set V,K⊆F ∧ IsCompact K ∧ (1-γ)*μ.real F<μ.real K:=by
  have hFfin:(μ F)≠⊤:=(hFb.measure_lt_top (μ:=μ)).ne
  have hpos:0<(1-γ)*μ.real F:=mul_pos (by linarith) hFp
  have hlt:(1-γ)*μ.real F<μ.real F:=by nlinarith
  have hr:ENNReal.ofReal ((1-γ)*μ.real F)<μ F:=by
    rw [←ENNReal.ofReal_toReal hFfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hFp).mpr hlt
  obtain ⟨K,hKF,hK,hrK⟩:=hF.measurableSet.exists_lt_isCompact_of_ne_top hFfin hr
  refine ⟨K,hKF,hK,?_⟩
  have H:=ENNReal.toReal_lt_toReal (ENNReal.ofReal_ne_top) (hK.measure_lt_top (μ:=μ)).ne |>.mpr hrK
  rw [ENNReal.toReal_ofReal hpos.le] at H
  exact H

/-- Actual finite circular-cylinder thickening, after transportation to
the original metric and common dilation to lengths at least one.
The supplied segment axes are the only directions used. -/
theorem actual_finite_thickening {I:Type*} (v:I→V) (hv:∀ i,1≤‖v i‖)
    {E F:Set V} (hE:IsOpen E) (hF:IsOpen F) (hEb:IsBounded E) (hFb:IsBounded F)
    (hEp:0<μ.real E) (hFp:0<μ.real F) {A δ γ:ℝ} (hA:1≤ A) (hδ:0<δ)
    (hγ:0<γ) (hγ1:γ<1)
    (hseg:∀ z∈F,∃ i c,centeredSegment c (v i)⊆E ∧ ∃ t:ℝ,|t|<A/2 ∧ z=c+t•v i):
    ∃ S:Finset (ActualTube V), S.Nonempty ∧
      (∀ P∈S,P.admissible δ ∧ ∃ i,P.displacement=v i) ∧
      0<μ.real (tubeUnion S 1) ∧
      (1-γ)*(μ.real F/μ.real E)≤μ.real (tubeUnion S A)/μ.real (tubeUnion S 1):=by
  classical
  obtain ⟨K,hKF,hK,hKvol⟩:=compact_fraction μ hF hFb hFp hγ hγ1
  have hKpos:0<μ.real K:=(mul_pos (by linarith) hFp).trans hKvol
  have hKne:K.Nonempty:=by by_contra! h;rw [h] at hKpos;simp at hKpos
  have hchoice:∀ z:K,∃ P:ActualTube V,P.admissible δ ∧
      (∃ i,P.displacement=v i) ∧ P.set 1⊆E ∧ z.val∈strictTube P.center P.displacement P.radius A:=by
    intro z
    obtain ⟨i,c,hI,t,ht,heq⟩:=hseg z.val (hKF z.property)
    obtain ⟨P,hc,hvP,hAdm,hPE⟩:=tube_exists_thickening hE hI (hv i) hδ
    have hvne:v i≠0:=by intro h;have H:=hv i;rw [h,norm_zero] at H;norm_num at H
    refine ⟨P,hAdm,⟨i,hvP⟩,hPE,?_⟩
    rw [hc,hvP,heq]
    exact extended_segment_strict hvne hAdm.2.1 ht
  choose tube htAdm htAxis htIn htStrict using hchoice
  let U:K→Set V:=fun z=>strictTube (tube z).center (tube z).displacement (tube z).radius A
  have hU:∀ z,IsOpen (U z):=fun _=>strictTube_open _ _ _ _
  have hcover:K⊆⋃ z:K,U z:=fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,htStrict ⟨z,hz⟩⟩
  obtain ⟨T,hT⟩:=hK.elim_finite_subcover U hU hcover
  let S:=T.image tube
  have hS:∀ P∈S,P.admissible δ ∧ ∃ i,P.displacement=v i:=by
    intro P hP
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hP
    exact ⟨htAdm z,htAxis z⟩
  have hSE:tubeUnion S 1⊆E:=by
    intro x hx
    obtain ⟨P,hP,hxP⟩:=mem_iUnion.mp hx |>.imp (fun _ H=>mem_iUnion.mp H)
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hP
    exact htIn z hxP
  have hSK:K⊆tubeUnion S A:=by
    intro x hx
    obtain ⟨z,hz,hxz⟩:=mem_iUnion.mp (hT hx) |>.imp (fun _ H=>mem_iUnion.mp H)
    exact mem_iUnion.mpr ⟨tube z,mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩,
      strictTube_subset _ _ _ _ hxz⟩⟩
  have hne:S.Nonempty:=by
    obtain ⟨x,hx⟩:=hKne
    obtain ⟨P,hP,_⟩:=mem_iUnion.mp (hSK hx) |>.imp (fun _ H=>mem_iUnion.mp H)
    exact ⟨P,hP⟩
  have hSpos:=tubeUnion_positive μ hne (fun P hP=>(hS P hP).1)
  have hEbound:μ.real (tubeUnion S 1)≤μ.real E:=measureReal_mono hSE (hEb.measure_lt_top (μ:=μ)).ne
  have hFbound:μ.real K≤μ.real (tubeUnion S A):=measureReal_mono hSK ((tubeUnion_bounded S A).measure_lt_top (μ:=μ)).ne
  refine ⟨S,hne,hS,hSpos,?_⟩
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ hEp hSpos).mpr
  calc
    _≤((1-γ)*μ.real F)*μ.real E:=mul_le_mul_of_nonneg_left hEbound (mul_nonneg (by linarith) hFp.le)
    _≤μ.real (tubeUnion S A)*μ.real E:=mul_le_mul_of_nonneg_right (hKvol.le.trans hFbound) hEp.le

end
end Directional

end

/-! ## Directional.TransportThickening -/

@[expose] public section

namespace Directional
open Set MeasureTheory Bornology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000

section Haar
variable {X Y:Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

def scaleEquiv (b:ℝ) (hb:b≠0):Y≃ₗ[ℝ]Y where
  toFun y:=b•y
  invFun y:=b⁻¹•y
  map_add' x y:=smul_add _ _ _
  map_smul' a y:=smul_comm _ _ _
  left_inv y:=by dsimp only; rw [smul_smul,inv_mul_cancel₀ hb,one_smul]
  right_inv y:=by dsimp only; rw [smul_smul,mul_inv_cancel₀ hb,one_smul]

/-- Under an arbitrary invertible linear change between the actual
finite-dimensional spaces, both true Haar volumes are multiplied by
the same positive scalar. -/
theorem actual_haar_image_scaling (U:X≃ₗ[ℝ]Y)
    (μ:Measure X) (ν:Measure Y) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]:
    ∃ c:ℝ,0<c ∧ ∀ E:Set X,MeasurableSet E→ν.real (U '' E)=c*μ.real E:=by
  let L:=U.symm.toContinuousLinearEquiv
  let ν':Measure X:=ν.map L
  letI : ν'.IsAddHaarMeasure:=ContinuousLinearEquiv.isAddHaarMeasure_map L ν
  let c:=Measure.addHaarScalarFactor ν' μ
  have hc:0<c:=Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν' μ
  have he:ν'=c•μ:=Measure.isAddLeftInvariant_eq_smul ν' μ
  refine ⟨(c:ℝ),by exact_mod_cast hc,fun E hE=>?_⟩
  have hp:L ⁻¹' E=U '' E:=by
    ext y;constructor
    · intro hy;exact ⟨U.symm y,hy,U.apply_symm_apply y⟩
    · rintro ⟨x,hx,rfl⟩
      change U.symm (U x)∈E
      simpa using hx
  have hh:=congrArg (fun m:Measure X=>m E) he
  change ν.map L E=(c•μ) E at hh
  rw [Measure.map_apply L.continuous.measurable hE,hp,Measure.smul_apply] at hh
  simp only [measureReal_def,hh]
  change (((c:ℝ≥0∞)*μ E).toReal)=(c:ℝ)*(μ E).toReal
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal]

lemma actual_segment_image (U:X≃ₗ[ℝ]Y) (c v:X):
    U '' centeredSegment c v=centeredSegment (U c) (U v):=by
  ext y
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,by simp⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨c+t•v,⟨t,ht,rfl⟩,by simp⟩

lemma linear_image_open (U:X≃ₗ[ℝ]Y) {E:Set X} (hE:IsOpen E):IsOpen (U '' E):=
  U.toContinuousLinearEquiv.isOpenMap E hE

lemma linear_image_bounded (U:X≃ₗ[ℝ]Y) {E:Set X} (hE:IsBounded E):IsBounded (U '' E):=
  U.toContinuousLinearEquiv.toContinuousLinearMap.lipschitz.isBounded_image hE
end Haar

section Transport
variable {X V:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Literal thickening after transportation (arbitrary invertible U),
with an extra explicit common dilation b and preservation of all
allowed axes. Each direction is a true transformed segment
displacement, not a coordinate approximation. -/
theorem actual_thickening_transport {I:Type*} [Fintype I]
    (μ:Measure X) (ν:Measure V) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (U:X≃ₗ[ℝ]V) (v:I→X) (hv:∀ i,v i≠0)
    {E F:Set X} (hE:IsOpen E) (hF:IsOpen F) (hEb:IsBounded E) (hFb:IsBounded F)
    (hEp:0<μ.real E) (hFp:0<μ.real F) {A δ γ:ℝ} (hA:1≤ A) (hδ:0<δ)
    (hγ:0<γ) (hγ1:γ<1)
    (hseg:∀ z∈F,∃ i c,centeredSegment c (v i)⊆E ∧ ∃ t:ℝ,|t|<A/2 ∧ z=c+t•v i):
    ∃ b:ℝ,0<b ∧ ∃ S:Finset (ActualTube V),S.Nonempty ∧
      (∀ P∈S,P.admissible δ ∧ ∃ i,P.displacement=b•U (v i)) ∧
      0<ν.real (tubeUnion S 1) ∧
      (1-γ)*(μ.real F/μ.real E)≤ν.real (tubeUnion S A)/ν.real (tubeUnion S 1):=by
  classical
  let b:ℝ:=1+∑ i,‖U (v i)‖⁻¹
  have hb:0<b:=by dsimp [b];positivity
  have hvp (i:I):0<‖U (v i)‖:=norm_pos_iff.mpr
    (fun he=>hv i (U.injective (he.trans U.map_zero.symm)))
  have hbnd (i:I):‖U (v i)‖⁻¹≤ b:=by
    dsimp [b]
    exact (Finset.single_le_sum (fun j _=>inv_nonneg.mpr (norm_nonneg (U (v j)))) (Finset.mem_univ i)).trans
      (by linarith)
  let L:X≃ₗ[ℝ]V:=U.trans (scaleEquiv b hb.ne')
  have hL (u:X):L u=b•U u:=rfl
  have hvL (i:I):1≤‖L (v i)‖:=by
    rw [hL,norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    have H:=mul_le_mul_of_nonneg_right (hbnd i) (hvp i).le
    rw [inv_mul_cancel₀ (hvp i).ne'] at H
    exact H
  obtain ⟨c,hcp,hc⟩:=actual_haar_image_scaling L μ ν
  have hE':ν.real (L '' E)=c*μ.real E:=hc E hE.measurableSet
  have hF':ν.real (L '' F)=c*μ.real F:=hc F hF.measurableSet
  have hseg':∀ z∈L '' F,∃ i q,centeredSegment q (L (v i))⊆L '' E ∧
      ∃ t:ℝ,|t|<A/2 ∧ z=q+t•L (v i):=by
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨i,q,hqe,t,ht,rfl⟩:=hseg x hx
    refine ⟨i,L q,?_,t,ht,by simp⟩
    rw [←actual_segment_image]
    exact image_mono hqe
  obtain ⟨S,hS,hAdm,hSpos,hgain⟩:=actual_finite_thickening ν (fun i=>L (v i)) hvL
    (linear_image_open L hE) (linear_image_open L hF) (linear_image_bounded L hEb)
    (linear_image_bounded L hFb) (by rw [hE'];exact mul_pos hcp hEp)
    (by rw [hF'];exact mul_pos hcp hFp) hA hδ hγ hγ1 hseg'
  rw [hE',hF',mul_div_mul_left _ _ hcp.ne'] at hgain
  refine ⟨b,hb,S,hS,?_,hSpos,hgain⟩
  intro P hP
  obtain ⟨hadm,i,hi⟩:=hAdm P hP
  exact ⟨hadm,i,hi.trans (hL _)⟩
end Transport
end
end Directional

end

/-! ## Directional.TubeScaling -/

@[expose] public section
namespace Directional
open MeasureTheory Set Metric Bornology
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def axialForm (v:V):Form V where
  toFun:=axialParam v
  map_add' a b:=by unfold axialParam;rw [inner_add_right,add_div]
  map_smul' c a:=by unfold axialParam;rw [real_inner_smul_right,smul_eq_mul,mul_div_assoc];rfl

lemma axialForm_self {v:V} (hv:v≠0):axialForm v v=1:=by
  change axialParam v v=1
  simpa using axialParam_smul_self hv 1

lemma axialParam_add_smul {v:V} (hv:v≠0) (x:V) (t:ℝ):
    axialParam v (x+t•v)=axialParam v x+t:=by
  change axialForm v (x+t•v)=axialForm v x+t
  rw [map_add,map_smul,axialForm_self hv,smul_eq_mul,mul_one]

lemma transversePart_add_smul {v:V} (hv:v≠0) (x:V) (t:ℝ):
    transversePart v (x+t•v)=transversePart v x:=by
  unfold transversePart
  rw [axialParam_add_smul hv,add_smul]
  abel

lemma tubeSplit_image {v:V} (hv:v≠0) (r A:ℝ):
    chartSplit (axialForm v) v (axialForm_self hv) '' circularTube 0 v r A =
      Icc (-A/2) (A/2) ×ˢ {x:LinearMap.ker (axialForm v) | ‖x‖≤ r}:=by
  let L:=chartSplit (axialForm v) v (axialForm_self hv)
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h:(|axialParam v x|≤ A/2 ∧ ‖transversePart v x‖≤ r):=by simpa [circularTube] using hx
    exact ⟨by change -A/2≤ axialParam v x ∧ axialParam v x≤ A/2
              simpa [neg_div] using abs_le.mp h.1,h.2⟩
  · intro hz
    refine ⟨L.symm z,?_,L.apply_symm_apply z⟩
    have hr:=L.apply_symm_apply z
    have h1:axialParam v (L.symm z)=z.1:=congrArg Prod.fst hr
    have h2:transversePart v (L.symm z)=z.2.val:=congrArg (fun w=>w.2.val) hr
    change |axialParam v (L.symm z-0)|≤ A/2 ∧ ‖transversePart v (L.symm z-0)‖≤ r
    rw [sub_zero,h1,h2]
    exact ⟨abs_le.mpr (by simpa [neg_div] using hz.1),hz.2⟩

lemma tube_center_measure (μ:Measure V) [μ.IsAddHaarMeasure] (c v:V) (r A:ℝ):
    μ (circularTube c v r A)=μ (circularTube 0 v r A):=by
  rw [←measure_preimage_add_right μ (-c) (circularTube 0 v r A)]
  congr 1
  ext x
  simp [circularTube,sub_eq_add_neg]

/-- The volume of the actual circular tube changes by exactly A under
length-only dilation, even after arbitrary choice of midpoint. -/
theorem actual_tube_volume_scaling_real (μ:Measure V) [μ.IsAddHaarMeasure]
    {c v:V} (hv:v≠0) (r:ℝ) {A:ℝ} (hA:0≤ A):
    μ.real (circularTube c v r A)=A*μ.real (circularTube c v r 1):=by
  let H:=LinearMap.ker (axialForm v)
  let ν:Measure H:=Measure.addHaar
  let ρ:Measure (ℝ×H):=volume.prod ν
  letI : ν.IsAddHaarMeasure:=by dsimp [ν];infer_instance
  letI : ρ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let L:=chartSplit (axialForm v) v (axialForm_self hv)
  let K:Set H:={x|‖x‖≤ r}
  obtain ⟨k,hk,hscale⟩:=actual_haar_image_scaling L μ ρ
  have hformula (B:ℝ) (hB:0≤ B):k*μ.real (circularTube 0 v r B)=B*ν.real K:=by
    rw [←hscale _ (circularTube_closed _ _ _ _).measurableSet]
    change ρ.real (L '' circularTube 0 v r B)=_
    rw [tubeSplit_image hv]
    change (ρ (Icc (-B/2) (B/2) ×ˢ K)).toReal=_
    rw [show ρ=volume.prod ν from rfl,Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith:0≤ B/2-(-B/2))]
    ring_nf
    rfl
  have h:=hformula A hA
  have h1:=hformula 1 zero_le_one
  simp only [one_mul] at h1
  have he:k*μ.real (circularTube 0 v r A)=k*(A*μ.real (circularTube 0 v r 1)):=by
    rw [h,h1.symm];ring
  have ht:=mul_left_cancel₀ hk.ne' he
  simpa only [measureReal_def,tube_center_measure μ c v] using ht

theorem actual_tube_volume_scaling (μ:Measure V) [μ.IsAddHaarMeasure]
    {c v:V} (hv:v≠0) (r:ℝ) {A:ℝ} (hA:0≤ A):
    μ (circularTube c v r A)=ENNReal.ofReal A*μ (circularTube c v r 1):=by
  have h:=actual_tube_volume_scaling_real μ hv r hA (c:=c)
  have h1:μ (circularTube c v r 1)≠⊤:=((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne
  have h2:μ (circularTube c v r A)≠⊤:=((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne
  apply congrArg ENNReal.ofReal at h
  rwa [measureReal_def,measureReal_def,ENNReal.ofReal_mul hA,ENNReal.ofReal_toReal h1,ENNReal.ofReal_toReal h2] at h
end
end Directional

end
