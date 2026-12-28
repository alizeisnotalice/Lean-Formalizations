module
public import R552.ActualSmallForwardData
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def smallForwardA (n : ℕ) (hn : 0<n) (p : StrictExponent) (y : ℝ) : ℝ :=
  if 0 < |y| then -(smallForwardH n hn p (((|y|:ℝ):ℂ)*Complex.I)).re else 0

theorem smallForwardA_nonneg {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) (y : ℝ) :
    0≤smallForwardA n hn p y := by
  unfold smallForwardA
  split
  · rename_i hy
    have H := smallForwardH_re_nonpositive hn p hp (w:=((|y|:ℝ):ℂ)*Complex.I)
      (by simp [upperHalfPlane,Complex.mul_im,hy])
      (by simp [Complex.mul_re]) (by simp [Complex.mul_re]; positivity)
    linarith
  · exact le_rfl

theorem smallForwardA_even {n : ℕ} (hn : 0<n) (p : StrictExponent) (y : ℝ) :
    smallForwardA n hn p (-y)=smallForwardA n hn p y := by simp [smallForwardA,abs_neg]

theorem smallForwardH_continuousAt_upper {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hy : z∈upperHalfPlane) (h0 : 0≤z.re) (h1 : z.re≤(n+1:ℝ)) :
    ContinuousAt (smallForwardH n hn p) z := by
  unfold smallForwardH
  exact (((actualComparisonF_derivative hn p hy (smallForwardPhysical_domain p hp.le hy h0 h1)).continuousAt.div_const _).sub continuousAt_id).sub continuousAt_const

theorem smallForwardFullH_continuousAt_upper {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hy : z∈upperHalfPlane) (h0 : 0≤z.re) (h1 : z.re≤(n+1:ℝ)) :
    ContinuousAt (smallForwardFullH n hn p) z :=
  (smallForwardH_continuousAt_upper hn p hp hy h0 h1).congr_of_eventuallyEq
    ((show ∀ᶠ w in 𝓝 z,w∈upperHalfPlane from actual_upperHalfPlane_open.mem_nhds hy).mono
      (fun w hw=>smallForwardFullH_upper_eq hn p hw))

theorem smallForwardA_continuousAt {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {y : ℝ} (hy : y≠0) : ContinuousAt (smallForwardA n hn p) y := by
  have hy' := abs_pos.mpr hy
  let z := ((|y|:ℝ):ℂ)*Complex.I
  have hc : ContinuousAt (fun t:ℝ=>((|t|:ℝ):ℂ)*Complex.I) y :=
    ((Complex.continuous_ofReal.comp continuous_abs).mul continuous_const).continuousAt
  have hF := smallForwardH_continuousAt_upper hn p hp (z:=z) (by simp [z,upperHalfPlane,Complex.mul_im,hy'])
    (by simp [z,Complex.mul_re]) (by simp [z,Complex.mul_re]; positivity)
  change ContinuousAt (smallForwardH n hn p) (((|y|:ℝ):ℂ)*Complex.I) at hF
  have HF : ContinuousAt (fun t:ℝ=>smallForwardH n hn p (((|t|:ℝ):ℂ)*Complex.I)) y := by
    change Tendsto (smallForwardH n hn p ∘ fun t:ℝ=>((|t|:ℝ):ℂ)*Complex.I) (𝓝 y) (𝓝 (smallForwardH n hn p (((|y|:ℝ):ℂ)*Complex.I)))
    exact hF.tendsto.comp hc.tendsto
  have H : ContinuousAt (fun t:ℝ=>-(smallForwardH n hn p (((|t|:ℝ):ℂ)*Complex.I)).re) y :=
    (Complex.continuous_re.continuousAt.comp HF).neg
  apply H.congr_of_eventuallyEq
  filter_upwards [(continuous_abs.continuousAt (x:=y)).tendsto.eventually (Ioi_mem_nhds hy')] with t ht
  exact if_pos ht

theorem smallForwardA_measurable {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    Measurable (smallForwardA n hn p) := by
  apply measurable_of_continuousOn_compl_singleton (a:=(0:ℝ))
  intro y hy
  exact (smallForwardA_continuousAt hn p hp (by simpa using hy)).continuousWithinAt

theorem smallForwardA_bound {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) (y : ℝ) :
    |smallForwardA n hn p y|≤(2*Real.pi)/smallForwardSlope n p+(n+1:ℝ)+|1/(p:ℝ)-1/2| := by
  have h := smallForwardA_nonneg hn p hp y
  rw [abs_of_nonneg h]
  unfold smallForwardA
  split
  · rename_i hy
    let z := ((|y|:ℝ):ℂ)*Complex.I
    have Hz := smallForward_actual_range hn p hp (w:=z)
      (by simp [z,upperHalfPlane,Complex.mul_im,hy]) (by simp [z,Complex.mul_re]) (by simp [z,Complex.mul_re]; positivity)
    unfold smallForwardH
    simp only [Complex.sub_re,Complex.div_ofReal_re,Complex.ofReal_re]
    have hr : z.re=0 := by simp [z,Complex.mul_re]
    change -((actualComparisonF n hn p z).re/smallForwardSlope n p-z.re-(1/(p:ℝ)-1/2))≤_
    rw [hr]
    linarith [div_nonneg Hz.2.1.le (smallForwardSlope_pos n p).le,
      div_nonneg (show 0≤2*Real.pi by positivity) (smallForwardSlope_pos n p).le,le_abs_self (1/(p:ℝ)-1/2)]
  · positivity [smallForwardSlope_pos n p]

theorem smallForward_left_re_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {y : ℝ} (hy : y≠0) :
    Tendsto (fun z=>(smallForwardFullH n hn p z).re) (𝓝[smallForwardHalfStrip n] ((y:ℂ)*Complex.I))
      (𝓝 (-smallForwardA n hn p y)) := by
  have hup (t : ℝ) (ht : 0<t) :
      Tendsto (fun z=>(smallForwardFullH n hn p z).re) (𝓝[smallForwardHalfStrip n] ((t:ℂ)*Complex.I))
        (𝓝 (-smallForwardA n hn p t)) := by
    let z := (t:ℂ)*Complex.I
    have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.mul_im,ht]
    have H := Complex.continuous_re.continuousAt.comp (smallForwardFullH_continuousAt_upper hn p hp hz
      (by simp [z,Complex.mul_re]) (by simp [z,Complex.mul_re]; positivity))
    have HH := H.tendsto.mono_left (nhdsWithin_le_nhds (s:=smallForwardHalfStrip n))
    change Tendsto (fun w=>(smallForwardFullH n hn p w).re) _ (𝓝 (smallForwardFullH n hn p z).re) at HH
    rw [smallForwardFullH_upper_eq hn p hz] at HH
    simpa [smallForwardA,abs_of_pos ht,ht,z] using HH
  rcases lt_or_gt_of_ne hy with h|h
  · have hT : Tendsto conj (𝓝[smallForwardHalfStrip n] ((y:ℂ)*Complex.I)) (𝓝[smallForwardHalfStrip n] (((-y:ℝ):ℂ)*Complex.I)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_,?_⟩
      · have H := (Complex.continuous_conj.tendsto ((y:ℂ)*Complex.I)).mono_left (nhdsWithin_le_nhds (s:=smallForwardHalfStrip n))
        have he : conj ((y:ℂ)*Complex.I)=((-y:ℝ):ℂ)*Complex.I := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
        rw [he] at H
        exact H
      · filter_upwards [self_mem_nhdsWithin] with w hw
        simpa [smallForwardHalfStrip,Complex.conj_re] using hw
    have H := (hup (-y) (by linarith)).comp hT
    rw [smallForwardA_even] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hs : w∈smallForwardStrip n := ⟨hw.1,hw.2.trans (by linarith)⟩
    change (smallForwardFullH n hn p (conj w)).re=_
    rw [smallForwardFullH_conj hn p hp hs,Complex.conj_re]
  · exact hup y h

end R552
