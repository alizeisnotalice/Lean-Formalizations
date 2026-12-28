module
public import R552.ActualToothReflectionGeometry
public import Mathlib.Analysis.Calculus.Deriv.Star
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothComparisonDomain (n : ℕ) (p : StrictExponent) (j : Fin (n+1)) : Set ℂ :=
    (actualToothDomain n p∩(toothReflection (toothCenter p j.val)) ⁻¹' actualToothDomain n p)∩
      verticalStrip (toothCenter p j.val) (toothCenter p j.val+toothPeriod n p)

def toothComparisonAnalytic (n : ℕ) (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) (w : ℂ) : ℂ :=
    Complex.I*(conj (toothQLog n hn p (toothReflection (toothCenter p j.val) w))+toothQLog n hn p w)

theorem toothComparisonAnalytic_re {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) (w : ℂ) :
    (toothComparisonAnalytic n hn p j w).re=
      toothQ n hn p (toothReflection (toothCenter p j.val) w)-toothQ n hn p w := by
  simp [toothComparisonAnalytic,toothQ,Complex.mul_re,Complex.add_im,Complex.conj_im]
  ring

theorem toothComparisonDomain_open {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) :
    IsOpen (toothComparisonDomain n p j) :=
  ((actualToothDomain_open hn p).inter ((actualToothDomain_open hn p).preimage (toothReflection_continuous _))).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))

theorem toothComparisonAnalytic_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) :
    AnalyticOnNhd ℂ (toothComparisonAnalytic n hn p j) (toothComparisonDomain n p j) := by
  apply DifferentiableOn.analyticOnNhd _ (toothComparisonDomain_open hn p j)
  intro w hw
  let c := toothCenter p j.val
  let f := toothQLog n hn p
  have h1 : DifferentiableAt ℂ f w := (toothQLog_analytic hn p w hw.1.1).differentiableAt
  have h2 : DifferentiableAt ℂ f (toothReflection c w) :=
    (toothQLog_analytic hn p _ hw.1.2).differentiableAt
  let g (v : ℂ) := f (((2*c:ℝ):ℂ)-v)
  have hg : DifferentiableAt ℂ g (conj w) := h2.comp (conj w) ((differentiableAt_const (((2*c:ℝ):ℂ))).sub differentiableAt_id)
  have hG := hg.conj_conj
  rw [Complex.conj_conj] at hG
  exact ((differentiableAt_const Complex.I).mul (hG.add h1)).differentiableWithinAt

theorem toothComparison_boundary_liminf {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    (hj : 2*j.val≤n) {v : ℂ} (hv : v∈closure (toothComparisonDomain n p j)) (hvout : v∉toothComparisonDomain n p j) :
    ∀ ε>0, ∀ᶠ w in 𝓝[toothComparisonDomain n p j] v,-ε≤(toothComparisonAnalytic n hn p j w).re := by
  let c := toothCenter p j.val
  let T := toothPeriod n p
  let R := toothReflection c
  let U := toothComparisonDomain n p j
  let Ω := actualToothDomain n p
  let Q := toothQ n hn p
  have hsub : U⊆Ω := fun w hw => hw.1.1
  have hsubR : MapsTo R U Ω := fun w hw => hw.1.2
  have hvΩ : v∈closure Ω := closure_mono hsub hv
  have hvR : R v∈closure Ω :=
    (isClosed_closure.preimage (toothReflection_continuous c)).closure_subset_iff.mpr
      (fun w hw => subset_closure (hsubR hw)) hv
  have hs : v.re∈Icc c (c+T) :=
    (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
      (show U⊆Complex.re ⁻¹' Icc c (c+T) from fun w hw => ⟨hw.2.1.le,hw.2.2.le⟩) hv
  have hsR : (R v).re∈Icc (c-T) c := by
    change c-T≤(R v).re ∧ (R v).re≤c
    rw [show (R v).re=2*c-v.re from toothReflection_re c v]
    constructor <;> linarith [hs.1,hs.2]
  have hTR : Tendsto R (𝓝[U] v) (𝓝[Ω] (R v)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨(toothReflection_continuous c).continuousAt.continuousWithinAt,
      Filter.Eventually.mono (show ∀ᶠ w in 𝓝[U] v,w∈U from self_mem_nhdsWithin) hsubR⟩
  intro ε hε
  have receiver (A B : ℝ) (hAB : B≤A) (hL : Tendsto Q (𝓝[U] v) (𝓝 B))
      (hR : Tendsto (Q ∘ R) (𝓝[U] v) (𝓝 A)) :
      ∀ᶠ w in 𝓝[U] v,-ε≤(toothComparisonAnalytic n hn p j w).re := by
    have H := (hR.sub hL).eventually_const_lt (show -ε<A-B by linarith)
    filter_upwards [H] with w hw
    rw [toothComparisonAnalytic_re]
    exact hw.le
  by_cases hvIn : v∈Ω
  · by_cases hvRIn : R v∈Ω
    · have hside : v.re=c ∨ v.re=c+T := by
        by_contra! h
        exact hvout ⟨⟨hvIn,hvRIn⟩,lt_of_le_of_ne hs.1 h.1.symm,lt_of_le_of_ne hs.2 h.2⟩
      have hval : Q (R v)=Q v := by
        rcases hside with h|h
        · congr 1
          apply Complex.ext
          · rw [show (R v).re=2*c-v.re from toothReflection_re c v,h]; ring
          · exact toothReflection_im c v
        · have he : R v=v-((2*T:ℝ):ℂ) := by
            apply Complex.ext
            · rw [show (R v).re=2*c-v.re from toothReflection_re c v,Complex.sub_re,Complex.ofReal_re,h]; ring
            · simp [R,toothReflection_im,Complex.sub_im]
          rw [he]
          exact actual_toothQ_two_minus_period hn p hvIn
      have hL : Tendsto Q (𝓝[U] v) (𝓝 (Q v)) :=
        (Complex.continuous_im.continuousAt.comp (toothQLog_analytic hn p v hvIn).continuousAt).continuousWithinAt
      have hR : Tendsto Q (𝓝[Ω] (R v)) (𝓝 (Q (R v))) :=
        (Complex.continuous_im.continuousAt.comp (toothQLog_analytic hn p _ hvRIn).continuousAt).continuousWithinAt
      exact receiver (Q (R v)) (Q v) hval.ge hL (hR.comp hTR)
    · obtain ⟨i,k,hArc⟩ := actual_toothDomain_boundary_arc p hvR hvRIn
      rcases actual_arc_left_strip_indices p j i k hArc hsR with h|⟨h,hi⟩
      · have hArc' : R v∈toothArc (toothCenter p i.val-T) := by simpa [h,T,sub_eq_add_neg] using hArc
        have H := (actual_toothQ_boundary_tooth_prev hn p i hArc').comp hTR
        have H' := H.eventually_const_lt (show Real.pi-ε<Real.pi by linarith)
        filter_upwards [H',self_mem_nhdsWithin] with w hw hwU
        have hQ := (toothQ_range hn p (hsub hwU)).2
        rw [toothComparisonAnalytic_re]
        change Real.pi-ε<Q (R w) at hw
        change -ε≤Q (R w)-Q w
        linarith
      · obtain ⟨l,hl⟩ := actual_arc_reflect_matching p j i hj hi
        have hArc' : R v∈toothArc (toothCenter p i.val) := by simpa [h] using hArc
        have hArc'' := toothReflection_arc (c:=c) hArc'
        change toothReflection c (toothReflection c v)∈toothArc (2*c-toothCenter p i.val) at hArc''
        rw [toothReflection_involutive c v,hl] at hArc''
        exact False.elim (hvIn l 0 (by simpa using (show v∈closedTooth (toothCenter p l.val) from ⟨hArc''.1,hArc''.2.le⟩)))
  · obtain ⟨i,k,hArc⟩ := actual_toothDomain_boundary_arc p hvΩ hvIn
    rcases actual_arc_right_strip_indices p j i k hArc hs with h|⟨h,hi⟩
    · have hArc' : v∈toothArc (toothCenter p i.val) := by simpa [h] using hArc
      have H := (actual_toothQ_boundary_tooth_zero hn p i hArc').mono_left (nhdsWithin_mono _ hsub)
      have H' := H.eventually_lt_const hε
      filter_upwards [H',self_mem_nhdsWithin] with w hw hwU
      have hQ := (toothQ_range hn p (hsubR hwU)).1
      rw [toothComparisonAnalytic_re]
      change Q w<ε at hw
      change -ε≤Q (R w)-Q w
      linarith
    · obtain ⟨l,hl⟩ := actual_arc_reflect_matching p j i hj hi
      have hArc' : v∈toothArc (toothCenter p i.val+T) := by simpa [h,T] using hArc
      have hArc'' := toothReflection_arc (c:=c) hArc'
      have hArcR : R v∈toothArc (toothCenter p l.val-T) := by
        rw [←hl,show 2*toothCenter p j.val-toothCenter p i.val-T=2*c-(toothCenter p i.val+T) by ring]
        exact hArc''
      have H := (actual_toothQ_boundary_tooth_next hn p i hArc').mono_left (nhdsWithin_mono _ hsub)
      have H' := (actual_toothQ_boundary_tooth_prev hn p l hArcR).comp hTR
      exact receiver Real.pi Real.pi le_rfl H H'

theorem actual_tooth_reflection_comparison {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    (hj : 2*j.val≤n) {w : ℂ} (hw : w∈toothComparisonDomain n p j) :
    toothQ n hn p w≤toothQ n hn p (toothReflection (toothCenter p j.val) w) := by
  have hL (v : ℂ) (hv : v∈toothComparisonDomain n p j) : -Real.pi≤(toothComparisonAnalytic n hn p j v).re := by
    rw [toothComparisonAnalytic_re]
    linarith [(toothQ_range hn p hv.1.1).2,(toothQ_range hn p hv.1.2).1]
  have H := real_analytic_strip_minimum_liminf
    (show toothCenter p j.val<toothCenter p j.val+toothPeriod n p by linarith [toothPeriod_pos n p])
    (toothComparisonDomain_open hn p j) (show toothComparisonDomain n p j⊆_ from inter_subset_right)
    (toothComparisonAnalytic_analytic hn p j) hL
    (fun v hv hvout => toothComparison_boundary_liminf hn p j hj hv hvout) hw
  rw [toothComparisonAnalytic_re] at H
  exact sub_nonneg.mp H
end R552
