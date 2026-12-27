module

public import R466.ActualRectangleMaximal
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Fourier.AddCircle

/-! Preserve the paper's total, homogeneous extended L^p formula on arbitrary
functions. The new Mathlib eLpNorm sets the value to infinity for non-AE-strongly
measurable functions. The original formula has no such measurability guard.
On the actual measurable traces and same p, the two formulas agree exactly. -/

@[expose] public section
namespace R466
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

def paperELpNorm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (f : X → E) (p : ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  open scoped Classical in
  if p = 0 then 0 else if p = ∞ then eLpNormEssSup f μ else eLpNorm' f p.toReal μ

theorem paperELpNorm_eq_new {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {f : X → E} {μ : Measure X} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    paperELpNorm f p μ = MeasureTheory.eLpNorm f p μ := by
  simp [paperELpNorm, MeasureTheory.eLpNorm, hf]

theorem paperELpNorm_le_new {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (f : X → E) (p : ℝ≥0∞) (μ : Measure X) :
    paperELpNorm f p μ ≤ MeasureTheory.eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (paperELpNorm_eq_new hf p).le
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

/-- The old formula and the current Mathlib seminorm cannot be identified
unconditionally on arbitrary functions, even at exponent zero. -/
theorem paperELpNorm_nonmeasurable_zero {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {f : X → E} {μ : Measure X}
    (hf : ¬ AEStronglyMeasurable f μ) :
    paperELpNorm f 0 μ = 0 ∧ MeasureTheory.eLpNorm f 0 μ = ∞ :=
  ⟨by simp [paperELpNorm], eLpNorm_of_not_aestronglyMeasurable hf⟩

theorem paperELpNorm_eq_lintegral_rpow_enorm {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {f : X → E} {μ : Measure X} {p : ℝ≥0∞}
    (h0 : p ≠ 0) (ht : p ≠ ∞) :
    paperELpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  simp [paperELpNorm, h0, ht, eLpNorm']

/-- The semantic distinction persists for a positive finite exponent, not
just the zero-exponent case: the old seminorm uses norm powers alone. -/
theorem paperELpNorm_nonmeasurable_unit {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {f : X → E} {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0) (ht : p ≠ ∞)
    (hf : ¬ AEStronglyMeasurable f μ) (hunit : ∀ x, ‖f x‖ₑ = 1) :
    paperELpNorm f p μ = 1 ∧ MeasureTheory.eLpNorm f p μ = ∞ := by
  refine ⟨?_, eLpNorm_of_not_aestronglyMeasurable hf⟩
  rw [paperELpNorm_eq_lintegral_rpow_enorm hp ht]
  simp [hunit]

theorem paperELpNorm_one_eq_lintegral_enorm {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {f : X → E} {μ : Measure X} :
    paperELpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rw [paperELpNorm_eq_lintegral_rpow_enorm one_ne_zero ENNReal.one_ne_top]
  simp

@[simp] theorem paperELpNorm_zero {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} : paperELpNorm (0 : X → E) p μ = 0 := by
  rw [paperELpNorm_eq_new aestronglyMeasurable_zero]
  exact eLpNorm_zero

theorem paperELpNorm_neg {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (f : X → E) (p : ℝ≥0∞) (μ : Measure X) :
    paperELpNorm (-f) p μ = paperELpNorm f p μ := by
  by_cases h0 : p = 0
  · simp [paperELpNorm,h0]
  by_cases ht : p = ∞
  · simp [paperELpNorm,h0,ht,eLpNormEssSup_eq_essSup_eNorm]
  · simp [paperELpNorm,h0,ht,eLpNorm'_neg]

theorem paperELpNorm_const_smul {X : Type*} [MeasurableSpace X]
    (c : ℂ) (f : X → ℂ) (p : ℝ≥0∞) (μ : Measure X) :
    paperELpNorm (c • f) p μ = ‖c‖ₑ * paperELpNorm f p μ := by
  by_cases h0 : p = 0
  · simp [paperELpNorm,h0]
  by_cases ht : p = ∞
  · simp [paperELpNorm,h0,ht,eLpNormEssSup_const_smul]
  · simp only [paperELpNorm,h0,ht,if_false]
    exact eLpNorm'_const_smul c (ENNReal.toReal_pos h0 ht)

theorem paperELpNorm_congr_ae {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f g : X → E} {p : ℝ≥0∞} (hf : f =ᵐ[μ] g) :
    paperELpNorm f p μ = paperELpNorm g p μ := by
  by_cases h0 : p = 0
  · simp [paperELpNorm,h0]
  by_cases ht : p = ∞
  · simp only [paperELpNorm,h0,ht,if_false,if_true]
    exact eLpNormEssSup_congr_ae hf
  · simp only [paperELpNorm,h0,ht,if_false]
    exact eLpNorm'_congr_ae hf

theorem paperELpNorm_add_le {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f g : X → E} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hp : 1 ≤ p) :
    paperELpNorm (f+g) p μ ≤ paperELpNorm f p μ + paperELpNorm g p μ := by
  rw [paperELpNorm_eq_new (hf.add hg),paperELpNorm_eq_new hf,paperELpNorm_eq_new hg]
  exact eLpNorm_add_le hp

theorem paperELpNorm_le_eLpNorm_of_exponent_le {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → E} {p q : ℝ≥0∞} (hpq : p ≤ q) (hf : AEStronglyMeasurable f μ) :
    paperELpNorm f p μ ≤ paperELpNorm f q μ := by
  rw [paperELpNorm_eq_new hf,paperELpNorm_eq_new hf]
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq

theorem paperELpNorm_le_of_ae_bound {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {f : X → E} {p : ℝ≥0∞} {C : ℝ} (hf : AEStronglyMeasurable f μ)
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    paperELpNorm f p μ ≤ μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal C := by
  rw [paperELpNorm_eq_new hf]
  exact eLpNorm_le_of_ae_bound hf hC

theorem paperELpNorm_lim_le_liminf_eLpNorm {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞}
    {f : ℕ → X → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (g : X → E)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds (g x))) :
    paperELpNorm g p μ ≤ atTop.liminf (fun n => paperELpNorm (f n) p μ) := by
  have hm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop hf hg
  rw [paperELpNorm_eq_new hm]
  have he : (fun n => paperELpNorm (f n) p μ) = fun n => MeasureTheory.eLpNorm (f n) p μ :=
    funext (fun n => paperELpNorm_eq_new (hf n) p)
  rw [he]
  exact Lp.eLpNorm_lim_le_liminf_eLpNorm hf g hm hg

theorem paperELpNorm_finite_memLp {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞}
    {f : X → E} (hp : p ≠ 0) (hf : AEStronglyMeasurable f μ)
    (h : paperELpNorm f p μ < ∞) : MemLp f p μ := by
  apply (memLp_iff_eLpNorm_of_ne_zero hp).mpr
  rwa [←paperELpNorm_eq_new hf]

end
end R466
end

/-! ## R466.ActualOpenTents -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
universe u

/-- Positive-length arcs in the actual circumference-one quotient. All choices
of open/closed endpoints are permitted, as are saturated full arcs. -/
structure CircleArc where
  carrier:Set Torus1
  center:Torus1
  radius:ℝ
  radius_pos:0<radius
  measurable_carrier:MeasurableSet carrier
  ball_subset:ball center radius⊆carrier
  subset_closedBall:carrier⊆closedBall center radius

def torusMeasure (d:ℕ):Measure (Fin d→Torus1):=Measure.pi (fun _=>volume)
def arcRectangle {d:ℕ} (I:Fin d→CircleArc):Set (Fin d→Torus1):=univ.pi (fun j=>(I j).carrier)
def receiverRectangle {d:ℕ} (N:ℕ) (z:Fin d→ℂ) (θ:Fin d→Torus1):Set (Fin d→Torus1):=
  univ.pi (fun j=>closedBall (θ j) ((2:ℝ)^N*(1-‖z j‖)))

def nodeInTent {d:ℕ} (U:Set (Fin d→Torus1)) (z:Fin d→ℂ) (θ:Fin d→Torus1):Prop:=
  ∃ I:Fin d→CircleArc,arcRectangle I⊆U ∧ ∀ j,θ j∈(I j).carrier ∧
    1-‖z j‖≤volume.real (I j).carrier

theorem circle_ball_pos (x:Torus1) (r:ℝ) (hr:0<r):volume (closedBall x r)≠0:=by
  rw [circle_volume,ENNReal.ofReal_ne_zero_iff]
  exact lt_min (by norm_num) (by linarith)

theorem circle_ball_finite (x:Torus1) (r:ℝ) (hr:0<r):volume (closedBall x r)≠∞:=by
  rw [circle_volume]
  exact ENNReal.ofReal_ne_top

theorem arc_mass_lower (I:CircleArc):ENNReal.ofReal (min 1 I.radius)≤volume I.carrier:=by
  calc
    _=volume (closedBall I.center (I.radius/2)):=by rw [circle_volume];congr 2;ring
    _≤_:=measure_mono (Set.Subset.trans (closedBall_subset_ball (by linarith [I.radius_pos])) I.ball_subset)

theorem arc_mass_finite (I:CircleArc):volume I.carrier≠∞:=
  ne_of_lt ((measure_mono I.subset_closedBall).trans_lt (lt_top_iff_ne_top.mpr (circle_ball_finite _ _ I.radius_pos)))

theorem arc_mass_ne_zero (I:CircleArc):volume I.carrier≠0:=by
  have H:0<ENNReal.ofReal (min 1 I.radius):=ENNReal.ofReal_pos.mpr (lt_min (by norm_num) I.radius_pos)
  exact ne_of_gt (H.trans_le (arc_mass_lower I))

theorem enlarged_arc_volume (I:CircleArc) (h L:ℝ) (hh:0<h) (hL:0<L)
    (hI:h≤volume.real I.carrier):
    volume (closedBall I.center (I.radius+L*h))≤
      ENNReal.ofReal (2+2*L)*volume I.carrier:=by
  have hmass0:0≤volume.real I.carrier:=ENNReal.toReal_nonneg
  have hmass: min 1 I.radius≤volume.real I.carrier:=by
    have H:=ENNReal.toReal_mono (arc_mass_finite I) (arc_mass_lower I)
    rw [ENNReal.toReal_ofReal (show 0≤min 1 I.radius from le_min (by norm_num) I.radius_pos.le)] at H
    exact H
  rw [circle_volume,←ENNReal.ofReal_toReal (arc_mass_finite I),←ENNReal.ofReal_mul (by linarith : 0≤2+2*L)]
  apply ENNReal.ofReal_le_ofReal
  change min 1 (2*(I.radius+L*h))≤(2+2*L)*volume.real I.carrier
  by_cases H:I.radius≤1
  · rw [min_eq_right H] at hmass
    exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hI hL.le])
  · rw [min_eq_left (le_of_not_ge H)] at hmass
    exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hmass hL.le])

def circleStrongMax {d:ℕ} (f:(Fin d→Torus1)→ℝ≥0∞) :=
  productBallMax volume (denseBallCenter (X:=Torus1)) denseBallRadius d f

theorem circleStrongMax_measurable {d:ℕ} (f:(Fin d→Torus1)→ℝ≥0∞) (hf:Measurable f):
    Measurable (circleStrongMax f):=productBallMax_measurable volume _ _ d f hf

theorem circleStrongMax_strong_bounded {d:ℕ} (f:(Fin d→Torus1)→ℝ≥0∞) (hf:Measurable f)
    (K:ℝ≥0∞) (hK:K≠∞) (hfK:∀ x,f x≤K) {p:ℝ} (hp:1<p):
    (∫⁻ x,circleStrongMax f x^p ∂torusMeasure d)≤
      (ENNReal.ofReal (2^p)*(ENNReal.ofReal p*4)/ENNReal.ofReal (p-1))^d*
        (∫⁻ x,(f x)^p ∂torusMeasure d) :=
  productBallMax_strong_bounded volume 4 circle_volume_doubling denseBallCenter denseBallRadius
    (fun a=>(denseBallRadius_pos a).le)
    (fun a=>circle_ball_pos _ _ (denseBallRadius_pos a))
    (fun a=>circle_ball_finite _ _ (denseBallRadius_pos a)) hp d f hf K hK hfK

theorem receiver_point_maximal {d:ℕ} (N:ℕ) (U:Set (Fin d→Torus1)) (hU:MeasurableSet U)
    (z:Fin d→ℂ) (hz:∀ j,‖z j‖<1) (θ:Fin d→Torus1)
    (hTent:nodeInTent U z θ) (y:Fin d→Torus1) (hy:y∈receiverRectangle N z θ):
    1≤((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d*
      circleStrongMax (U.indicator (fun _=>1)) y:=by
  obtain ⟨I,hIU,hI⟩:=hTent
  let L:ℝ:=(2:ℝ)^N
  let Q:=arcRectangle I
  let r:Fin d→ℝ:=fun j=>(I j).radius+L*(1-‖z j‖)
  let Q':=univ.pi (fun j=>closedBall (I j).center (r j))
  let f: (Fin d→Torus1)→ℝ≥0∞:=U.indicator (fun _=>1)
  have hL:0<L:=by unfold L;positivity
  have hr:∀ j,0<r j:=fun j=>add_pos (I j).radius_pos (mul_pos hL (by linarith [hz j]))
  have hf:Measurable f:=measurable_const.indicator hU
  have hQ:MeasurableSet Q:=MeasurableSet.univ_pi (fun j=>(I j).measurable_carrier)
  have hQsub:Q⊆Q':=by
    intro x hx j hj
    have H: x j∈(I j).carrier:=hx j hj
    have H':dist (x j) (I j).center≤(I j).radius:=(I j).subset_closedBall H
    change dist (x j) (I j).center≤r j
    unfold r
    linarith [mul_pos hL (show 0<1-‖z j‖ by linarith [hz j])]
  have hyQ:∀ j,y j∈closedBall (I j).center (r j):=by
    intro j
    have H:dist (y j) (θ j)≤L*(1-‖z j‖):=hy j (mem_univ j)
    have H':dist (θ j) (I j).center≤(I j).radius:=(I j).subset_closedBall (hI j).1
    change dist (y j) (I j).center≤r j
    unfold r
    exact (dist_triangle _ _ _).trans (by linarith)
  have hQmass:torusMeasure d Q≠0:=by
    unfold Q arcRectangle torusMeasure
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun j _=>arc_mass_ne_zero (I j))
  have hQfinite:torusMeasure d Q≠∞:=by
    unfold Q arcRectangle torusMeasure
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top (fun j _=>arc_mass_finite (I j))
  have hQ'vol:torusMeasure d Q'≤(ENNReal.ofReal (2+2*L))^d*torusMeasure d Q:=by
    unfold Q' Q arcRectangle torusMeasure
    rw [Measure.pi_pi,Measure.pi_pi]
    calc
      _≤∏ j,ENNReal.ofReal (2+2*L)*volume (I j).carrier:=Finset.prod_le_prod' (fun j _=>
        enlarged_arc_volume (I j) (1-‖z j‖) L (by linarith [hz j]) hL (hI j).2)
      _=_:=by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hQint:torusMeasure d Q≤∫⁻ x in Q',f x ∂torusMeasure d:=by
    calc
      _=∫⁻ x,(Q.indicator (fun _=>1)) x ∂torusMeasure d:=by rw [lintegral_indicator_const hQ,one_mul]
      _=∫⁻ x in Q,(1:ℝ≥0∞) ∂torusMeasure d:=lintegral_indicator hQ _
      _=∫⁻ x in Q,f x ∂torusMeasure d:=by
        apply lintegral_congr_ae
        exact ae_restrict_of_forall_mem hQ (fun x hx=>by unfold f;rw [indicator_of_mem (hIU hx)])
      _≤_:=lintegral_mono' (Measure.restrict_mono hQsub le_rfl) le_rfl
  have H:=arbitrary_rectangle_integral_bound volume 4 circle_volume_doubling circle_ball_pos circle_ball_finite
    d f hf (fun j=>(I j).center) r hr y hyQ
  have H':(∫⁻ x in Q',f x ∂torusMeasure d)≤(4^2)^d*torusMeasure d Q'*circleStrongMax f y:=by
    unfold Q' torusMeasure
    rw [Measure.pi_pi]
    exact H
  have Hmass:torusMeasure d Q≤((ENNReal.ofReal (2+2*L))*4^2)^d*
      circleStrongMax f y*torusMeasure d Q:=by
    calc
      _≤_:=hQint
      _≤_:=H'
      _≤(4^2)^d*((ENNReal.ofReal (2+2*L))^d*torusMeasure d Q)*circleStrongMax f y:=
        mul_le_mul_left (mul_le_mul_right hQ'vol _) _
      _=_:=by rw [mul_pow];ac_rfl
  exact (ENNReal.mul_le_mul_iff_left hQmass hQfinite).mp (by simpa only [one_mul] using Hmass)
/-- All-open-set estimate for a finite collection of actual tents, assuming
the already established finite receiver packing. -/
theorem finite_tent_mass_bound {ι:Type u} [Fintype ι] {d:ℕ} (N:ℕ)
    (U:Set (Fin d→Torus1)) (hU:MeasurableSet U)
    (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<1)
    (θ:ι→Fin d→Torus1) (hTent:∀ i,nodeInTent U (z i) (θ i))
    (P:ℝ≥0∞)
    (hPack:ENNReal.ofReal (∑ i,∏ j,oneWeight (z i j))≤P*torusMeasure d (⋃ i,receiverRectangle N (z i) (θ i))):
    ENNReal.ofReal (∑ i,∏ j,oneWeight (z i j))≤
      P*(((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d)^2*(32:ℝ≥0∞)^d*torusMeasure d U:=by
  let R:=⋃ i,receiverRectangle N (z i) (θ i)
  let B:ℝ≥0∞:=((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d
  let f:(Fin d→Torus1)→ℝ≥0∞:=U.indicator (fun _=>1)
  let m:=circleStrongMax f
  have hf:Measurable f:=measurable_const.indicator hU
  have hm:Measurable m:=circleStrongMax_measurable _ hf
  have hR:MeasurableSet R:=MeasurableSet.iUnion (fun i=>MeasurableSet.univ_pi (fun j=>measurableSet_closedBall))
  have hp:∀ x,(R.indicator (fun _=>1)) x≤B^2*(m x)^2:=by
    intro x
    by_cases hx:x∈R
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      have H:=receiver_point_maximal N U hU (z i) (hz i) (θ i) (hTent i) x hi
      rw [indicator_of_mem hx,←mul_pow,←one_pow (M:=ℝ≥0∞) 2]
      exact pow_le_pow_left' H 2
    · simp [indicator_of_notMem hx]
  have Hmass:torusMeasure d R≤B^2*(32:ℝ≥0∞)^d*torusMeasure d U:=by
    calc
      _=∫⁻ x,R.indicator (fun _=>(1:ℝ≥0∞)) x ∂torusMeasure d:=by rw [lintegral_indicator_const hR,one_mul]
      _≤∫⁻ x,B^2*(m x)^2 ∂torusMeasure d:=lintegral_mono hp
      _=B^2*(∫⁻ x,(m x)^2 ∂torusMeasure d):=lintegral_const_mul _ (hm.pow_const _)
      _≤B^2*((32:ℝ≥0∞)^d*(∫⁻ x,f x^2 ∂torusMeasure d)):=by
        apply mul_le_mul_right
        have H:=circleStrongMax_strong_bounded f hf 1 ENNReal.one_ne_top
          (fun x=>by by_cases hx:x∈U <;> simp [f,hx]) (p:=2) (by norm_num)
        norm_num [ENNReal.rpow_natCast (n:=2)] at H ⊢
        exact H
      _=_:=by
        have he:∀ x,f x^2=f x:=by
          intro x
          by_cases hx:x∈U <;> simp [f,hx]
        simp only [he,mul_assoc]
        rw [show (∫⁻ x,f x ∂torusMeasure d)=torusMeasure d U by unfold f;rw [lintegral_indicator_const hU,one_mul]]
  exact hPack.trans ((mul_le_mul_right Hmass P).trans_eq (by unfold B;ac_rfl))

/-- Countable tent mass, not just a one-rectangle test. The finite packing must
hold for every finite subset of the original common node family. -/
theorem all_open_tent_mass {ι:Type u} {d:ℕ} (N:ℕ)
    (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<1) (θ:ι→Fin d→Torus1)
    (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,∏ j,oneWeight (z i j))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)))
    (U:Set (Fin d→Torus1)) (hU:MeasurableSet U):
    (∑' i,if nodeInTent U (z i) (θ i) then ENNReal.ofReal (∏ j,oneWeight (z i j)) else 0)≤
      P*(((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d)^2*(32:ℝ≥0∞)^d*torusMeasure d U:=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro J
  let T:=J.filter (fun i=>nodeInTent U (z i) (θ i))
  have hsub:∀ i∈T,nodeInTent U (z i) (θ i):=fun i hi=>(Finset.mem_filter.mp hi).2
  have hsum:(∑ i∈J,if nodeInTent U (z i) (θ i) then ENNReal.ofReal (∏ j,oneWeight (z i j)) else 0)=
      ∑ i∈T, ENNReal.ofReal (∏ j,oneWeight (z i j)):=by rw [Finset.sum_filter]
  rw [hsum,←ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.prod_nonneg (fun j _=>(oneWeight_pos _ (hz i j)).le))]
  have hp:=hPack T
  have hUeq:(⋃ i∈T,receiverRectangle N (z i) (θ i))=⋃ i:↥T,receiverRectangle N (z i.val) (θ i.val):=by
    ext x
    simp
  rw [hUeq,←Finset.sum_attach] at hp
  rw [←Finset.sum_attach]
  exact finite_tent_mass_bound N U hU (fun i:↥T=>z i.val) (fun i j=>hz i.val j)
    (fun i:↥T=>θ i.val) (fun i=>hsub i.val i.property) P hp
end
end R466

end

/-! ## R466.ActualCauchy -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

/-- Torus parameterization agrees with the actual complex circle map. -/
theorem radial_circlePoint_coe (R t:ℝ):
    (↑R:ℂ)*circlePoint (t:Torus1)=circleMap 0 R (2*Real.pi*t):=by
  rw [circlePoint,AddCircle.toCircle_apply_mk,Circle.coe_exp,circleMap_zero]
  congr 2
  ring

/-- Actual normalized Cauchy formula on the circle of radius R.
   No boundary function or evaluation axiom is assumed. -/
theorem actual_cauchy_torus (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    (∫ ξ:Torus1,((↑R:ℂ)*circlePoint ξ)*(((↑R:ℂ)*circlePoint ξ-w)⁻¹)*f ((↑R:ℂ)*circlePoint ξ))=f w := by
  have hwB:w∈ball (0:ℂ) R:=by simpa [Metric.mem_ball,dist_zero_right] using hw
  have H:=hf.circleIntegral_sub_inv_smul hwB
  let G:ℝ→ℂ:=fun t=>circleMap 0 R t*(circleMap 0 R t-w)⁻¹*f (circleMap 0 R t)
  have hG:(∮ z:ℂ in C(0,R),(z-w)⁻¹ • f z)=I*(∫ t in (0:ℝ)..2*Real.pi,G t):=by
    rw [circleIntegral,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [deriv_circleMap,smul_eq_mul,G]
    ring
  rw [hG,smul_eq_mul] at H
  have htorus:(∫ ξ:Torus1,((↑R:ℂ)*circlePoint ξ)*(((↑R:ℂ)*circlePoint ξ-w)⁻¹)*f ((↑R:ℂ)*circlePoint ξ))=
      (∫ t in (0:ℝ)..1,G (2*Real.pi*t)):=by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have He:=AddCircle.integral_preimage 1 (E:=ℂ) 0 (fun ξ:Torus1=>((↑R:ℂ)*circlePoint ξ)*(((↑R:ℂ)*circlePoint ξ-w)⁻¹)*f ((↑R:ℂ)*circlePoint ξ))
    simp only [zero_add,radial_circlePoint_coe] at He
    exact He.symm
  rw [htorus,intervalIntegral.integral_comp_mul_left G (by positivity : (2*Real.pi)≠0),mul_zero,mul_one]
  rw [Complex.real_smul]
  have hpi': (2*↑Real.pi:ℂ)≠0:=by exact_mod_cast (show 2*Real.pi≠0 by positivity)
  have hI: (I:ℂ)≠0:=I_ne_zero
  have H':(∫ t in (0:ℝ)..2*Real.pi,G t)=(2*↑Real.pi:ℂ)*f w:=by
    apply mul_left_cancel₀ hI
    simpa only [mul_assoc,mul_left_comm I] using H
  rw [H']
  push_cast
  field_simp

/-- Actual normalized Szegő reproducing formula at a strict interior radius. -/
theorem actual_cauchy_szego (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    (∫ ξ:Torus1,(1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ))⁻¹*f ((↑R:ℂ)*circlePoint ξ))=f w:=by
  rw [←actual_cauchy_torus f R hR w hw hf]
  apply integral_congr_ae
  filter_upwards with ξ
  let ζ:=circlePoint ξ
  have hζ:‖ζ‖=1:=circlePoint_norm _
  have hζ0:ζ≠0:=norm_ne_zero_iff.mp (by rw [hζ];norm_num)
  have hR0:(↑R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
  have hden:(↑R:ℂ)*ζ-w≠0:=by
    intro H
    have H':(↑R:ℂ)*ζ=w:=sub_eq_zero.mp H
    have Hn:=congrArg norm H'
    rw [norm_mul,hζ,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at Hn
    linarith
  have hmul:ζ*(starRingEnd ℂ) ζ=1:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hζ];norm_num
  have hratio:(1-(w/(↑R:ℂ))*(starRingEnd ℂ) ζ)=((↑R:ℂ)*ζ-w)/((↑R:ℂ)*ζ):=by
    field_simp [hR0,hζ0]
    linear_combination -w*hmul
  change (1-(w/(↑R:ℂ))*(starRingEnd ℂ) ζ)⁻¹ * f ((↑R:ℂ)*ζ)=
      (↑R:ℂ)*ζ*(((↑R:ℂ)*ζ-w)⁻¹)*f ((↑R:ℂ)*ζ)
  rw [hratio,inv_div,div_eq_mul_inv]
end
end R466

end

/-! ## R466.ActualHardyObjects -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

instance torusMeasure_isFinite (d:ℕ):IsFiniteMeasure (torusMeasure d):=by unfold torusMeasure;infer_instance

def polydisc (d:ℕ) (R:ℝ):Set (Fin d→ℂ):={z|∀ j,‖z j‖<R}
def closedPolydisc (d:ℕ) (R:ℝ):Set (Fin d→ℂ):={z|∀ j,‖z j‖≤R}

/-- Actual continuous separately holomorphic functions on the open polydisc.
The argument applies in this class and hence to every jointly holomorphic function. -/
def PolydiscAnalytic {d:ℕ} (f:(Fin d→ℂ)→ℂ):Prop :=
  ContinuousOn f (polydisc d 1) ∧
    ∀ z∈polydisc d 1, ∀ j, DifferentiableOn ℂ (fun w=>f (Function.update z j w)) (ball 0 1)

def radialPoint {d:ℕ} (R:ℝ) (ξ:Fin d→Torus1):Fin d→ℂ:=fun j=>(↑R:ℂ)*circlePoint (ξ j)
theorem radialPoint_continuous {d:ℕ} (R:ℝ):Continuous (radialPoint (d:=d) R):=
  continuous_pi (fun j=>continuous_const.mul (circlePoint_continuous.comp (continuous_apply j)))
theorem radialPoint_norm {d:ℕ} (R:ℝ) (hR:0≤R) (ξ:Fin d→Torus1) (j:Fin d):‖radialPoint R ξ j‖=R:=by
  rw [radialPoint,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]

theorem radialPoint_mem {d:ℕ} (R:ℝ) (hR:0≤R) (hR1:R<1) (ξ:Fin d→Torus1):
    radialPoint R ξ∈polydisc d 1:=fun j=>by rw [radialPoint_norm R hR ξ j];exact hR1

theorem radialFunction_continuous {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR:0≤R) (hR1:R<1):Continuous (fun ξ:Fin d→Torus1=>f (radialPoint R ξ)):=
  hf.1.comp_continuous (radialPoint_continuous R) (radialPoint_mem R hR hR1)

def cauchyKernel (R:ℝ) (w:ℂ) (ξ:Torus1):ℂ:=
  (1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ))⁻¹

theorem cauchyKernel_den_ne_zero (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (ξ:Torus1):
    1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)≠0:=by
  have H:‖(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)‖<1:=by
    rw [norm_mul,Complex.norm_conj,circlePoint_norm,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (div_lt_one hR).mpr hw
  intro he
  have h:=congrArg norm (sub_eq_zero.mp he)
  rw [norm_one] at h
  linarith

theorem cauchyKernel_continuous (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R):
    Continuous (cauchyKernel R w):=by
  apply Continuous.inv₀
  · exact continuous_const.sub (continuous_const.mul (Complex.continuous_conj.comp circlePoint_continuous))
  · exact cauchyKernel_den_ne_zero R hR w hw

theorem cons_mem_polydisc {n:ℕ} (a:ℂ) (ha:‖a‖<1) (x:Fin n→ℂ) (hx:x∈polydisc n 1):
    Fin.cons a x∈polydisc (n+1) 1:=by
  intro j
  cases j using Fin.cases with
  | zero => exact ha
  | succ j=>exact hx j

theorem continuous_cons_const {n:ℕ} (a:ℂ):Continuous (fun x:Fin n→ℂ=>Fin.cons (α:=fun _:Fin (n+1)=>ℂ) a x):=by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => exact continuous_const
  | succ j=>exact continuous_apply j

theorem analytic_slice_tail {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (a:ℂ) (ha:‖a‖<1):PolydiscAnalytic (fun x:Fin n→ℂ=>f (Fin.cons a x)):=by
  refine ⟨hf.1.comp (continuous_cons_const a).continuousOn (fun x hx=>cons_mem_polydisc a ha x hx),?_⟩
  intro x hx j
  refine (hf.2 (Fin.cons a x) (cons_mem_polydisc a ha x hx) j.succ).congr ?_
  intro w hw
  change f (Fin.cons a (Function.update x j w))=_
  rw [Fin.cons_update]

theorem analytic_slice_head {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (x:Fin n→ℂ) (hx:x∈polydisc n 1):
    DifferentiableOn ℂ (fun a:ℂ=>f (Fin.cons a x)) (ball 0 1):=by
  refine (hf.2 (Fin.cons 0 x) (cons_mem_polydisc 0 (by norm_num) x hx) 0).congr ?_
  intro w hw
  congr 1
  funext j
  cases j using Fin.cases with
  | zero=>simp
  | succ j=>simp [Function.update_of_ne (Fin.succ_ne_zero j)]

theorem cauchyProduct_integrand_continuous {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR:0<R) (hR1:R<1) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R):
    Continuous (fun ξ:Fin d→Torus1=>(∏ j,cauchyKernel R (w j) (ξ j))*f (radialPoint R ξ)):=
  (continuous_finsetProd _ (fun j _=>(cauchyKernel_continuous R hR _ (hw j)).comp (continuous_apply j))).mul
    (radialFunction_continuous f hf R hR.le hR1)

/-- True product Cauchy formula on the normalized torus. -/
theorem actual_product_cauchy {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR:0<R) (hR1:R<1) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R):
    (∫ ξ:Fin d→Torus1,(∏ j,cauchyKernel R (w j) (ξ j))*f (radialPoint R ξ) ∂torusMeasure d)=f w:=by
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f (radialPoint R ξ)=f w:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.real,Measure.pi_empty_univ]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℂ:=fun ξ=>(∏ j,cauchyKernel R (w j) (ξ j))*f (radialPoint R ξ)
    have hG:Continuous G:=cauchyProduct_integrand_continuous f hf R hR hR1 w hw
    have hGc:Integrable G (torusMeasure (n+1)):=by
      rw [←integrableOn_univ]
      exact hG.continuousOn.integrableOn_compact isCompact_univ
    change (∫ ξ,G ξ ∂torusMeasure (n+1))=f w
    unfold torusMeasure
    have Hpres:=((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>(volume:Measure Torus1)) 0).symm)
    rw [← Hpres.integral_comp']
    have hi:Integrable (fun p:Torus1×(Fin n→Torus1)=>G (Fin.cons p.1 p.2)) (volume.prod (torusMeasure n)):=by
      rw [←integrableOn_univ]
      apply ContinuousOn.integrableOn_compact isCompact_univ
      apply Continuous.continuousOn
      exact hG.comp (continuous_pi (fun j=>by cases j using Fin.cases with
        | zero=>exact continuous_fst
        | succ j=>exact (continuous_apply j).comp continuous_snd))
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
      Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
    change (∫ x:Torus1×(Fin n→Torus1),G (Fin.cons x.1 x.2) ∂volume.prod (torusMeasure n))=f w
    rw [integral_prod _ hi]
    have He:∀ a:Torus1,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n)=
        cauchyKernel R (w 0) a*f (Fin.cons ((↑R:ℂ)*circlePoint a) (Fin.tail w)):=by
      intro a
      have hA:‖(↑R:ℂ)*circlePoint a‖<1:=by
        rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR];exact hR1
      have hs:=ih (fun x=>f (Fin.cons ((↑R:ℂ)*circlePoint a) x)) (analytic_slice_tail f hf _ hA)
        (Fin.tail w) (fun j=>hw j.succ)
      calc
        _=∫ y:Fin n→Torus1,cauchyKernel R (w 0) a*((∏ j:Fin n,cauchyKernel R (w j.succ) (y j))*f (Fin.cons ((↑R:ℂ)*circlePoint a) (radialPoint R y))) ∂torusMeasure n:=by
          apply integral_congr_ae
          filter_upwards with y
          unfold G
          rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
          simp only [Fin.cons_succ]
          congr 2
          apply congrArg f
          funext j
          cases j using Fin.cases <;> rfl
        _=_:=by rw [integral_const_mul]
                exact congrArg (fun t=>cauchyKernel R (w 0) a*t) hs
    change (∫ a:Torus1,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n))=f w
    simp only [He]
    unfold cauchyKernel
    rw [actual_cauchy_szego (fun a=>f (Fin.cons a (Fin.tail w))) R hR (w 0) (hw 0)
      ((analytic_slice_head f hf (Fin.tail w) (fun j=>lt_trans (hw j.succ) hR1)).mono
        (fun a ha=>by change dist a 0<1;rw [dist_zero_right];exact lt_of_le_of_lt (by simpa [dist_zero_right] using ha) hR1))]
    rw [Fin.cons_self_tail]
end
end R466

end

/-! ## R466.ActualHardyNorm -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

instance torusMeasure_probability (d:ℕ):IsProbabilityMeasure (torusMeasure d):=by
  refine ⟨?_⟩
  unfold torusMeasure
  rw [←Set.pi_univ,Measure.pi_pi]
  simp [AddCircle.measure_univ]

abbrev HardyRadius:={R:ℝ//0<R∧R<1}

def hardyENorm (d:ℕ) (p:ℝ) (f:(Fin d→ℂ)→ℂ):ℝ≥0∞:=
  ⨆ R:HardyRadius,paperELpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d)

theorem hardyENorm_eq_new_of_analytic {d : ℕ} (p : ℝ)
    (f : (Fin d → ℂ) → ℂ) (hf : PolydiscAnalytic f) :
    hardyENorm d p f =
      ⨆ R : HardyRadius, MeasureTheory.eLpNorm (fun ξ => f (radialPoint R.val ξ))
        (ENNReal.ofReal p) (torusMeasure d) := by
  unfold hardyENorm
  congr 1
  funext R
  exact paperELpNorm_eq_new
    (radialFunction_continuous f hf R.val R.2.1.le R.2.2).aestronglyMeasurable _

theorem radial_eLpNorm_le {d:ℕ} (p:ℝ) (f:(Fin d→ℂ)→ℂ) (R:HardyRadius):
    paperELpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d)≤hardyENorm d p f:=
  le_iSup (fun R:HardyRadius=>paperELpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d)) R

theorem hardyENorm_zero (d:ℕ) (p:ℝ):hardyENorm d p 0=0:=by
  change (⨆ _ : HardyRadius, paperELpNorm (0 : (Fin d → Torus1) → ℂ) (ENNReal.ofReal p) (torusMeasure d)) = 0
  simp

theorem hardyENorm_add_le {d:ℕ} {p:ℝ} (hp:1≤p) (f g:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hg:PolydiscAnalytic g):
    hardyENorm d p (f+g)≤hardyENorm d p f+hardyENorm d p g:=by
  apply iSup_le
  intro R
  calc
    _≤paperELpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d)+
        paperELpNorm (fun ξ=>g (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d):=
      paperELpNorm_add_le (radialFunction_continuous f hf _ R.2.1.le R.2.2).aestronglyMeasurable
        (radialFunction_continuous g hg _ R.2.1.le R.2.2).aestronglyMeasurable (by exact_mod_cast ENNReal.ofReal_le_ofReal hp)
    _≤_:=add_le_add (radial_eLpNorm_le p f R) (radial_eLpNorm_le p g R)

theorem hardyENorm_neg {d:ℕ} (p:ℝ) (f:(Fin d→ℂ)→ℂ):hardyENorm d p (-f)=hardyENorm d p f:=by
  unfold hardyENorm
  congr 1
  funext R
  exact paperELpNorm_neg (fun ξ=>f (radialPoint R.val ξ)) _ _

theorem cauchyKernel_norm_bound (R:ℝ) (hR:0<R) (w:ℂ) (t:ℝ) (ht:‖w‖≤t)
    (htR:t<R) (ξ:Torus1):
    ‖cauchyKernel R w ξ‖≤1/(1-t/R):=by
  have hden:1-t/R≤‖1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)‖:=by
    have H:=norm_le_insert' (1:ℂ) ((w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ))
    rw [norm_one,norm_mul,Complex.norm_conj,circlePoint_norm,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at H
    have H':‖w‖/R≤t/R:=div_le_div_of_nonneg_right ht hR.le
    linarith
  have hpos:0<1-t/R:=sub_pos.mpr ((div_lt_one hR).mpr htR)
  rw [cauchyKernel,norm_inv]
  simpa [one_div] using (inv_le_inv₀ (lt_of_lt_of_le hpos hden) hpos).mpr hden

theorem product_cauchy_norm_bound {d:ℕ} (R:ℝ) (hR:0<R) (w:Fin d→ℂ) (t:ℝ) (ht:∀ j,‖w j‖≤t)
    (htR:t<R) (ξ:Fin d→Torus1):
    ‖∏ j,cauchyKernel R (w j) (ξ j)‖≤(1/(1-t/R))^d:=by
  rw [norm_prod]
  calc
    _≤∏ j:Fin d,(1/(1-t/R)):=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>cauchyKernel_norm_bound R hR _ t (ht j) htR _)
    _=_:=by simp

/-- Actual locally uniform trace evaluation bound from Cauchy and normalized Haar. -/
theorem hardy_eval_bound {d:ℕ} {p:ℝ} (hp:1≤p) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:HardyRadius) (w:Fin d→ℂ) (t:ℝ) (ht:∀ j,‖w j‖≤t) (htR:t<R.val):
    ENNReal.ofReal ‖f w‖≤ENNReal.ofReal ((1/(1-t/R.val))^d)*hardyENorm d p f:=by
  let K:ℝ:=(1/(1-t/R.val))^d
  have hK:0≤K:=pow_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_iff₀ R.2.1).mpr (by simpa using htR.le)))) _
  let G:(Fin d→Torus1)→ℂ:=fun ξ=>(∏ j,cauchyKernel R.val (w j) (ξ j))*f (radialPoint R.val ξ)
  have hG:Continuous G:=cauchyProduct_integrand_continuous f hf _ R.2.1 R.2.2 w (fun j=>lt_of_le_of_lt (ht j) htR)
  have hGc:Integrable G (torusMeasure d):=by rw [←integrableOn_univ];exact hG.continuousOn.integrableOn_compact isCompact_univ
  have hfC:=radialFunction_continuous f hf R.val R.2.1.le R.2.2
  have hfI:Integrable (fun ξ=>f (radialPoint R.val ξ)) (torusMeasure d):=by
    rw [←integrableOn_univ];exact hfC.continuousOn.integrableOn_compact isCompact_univ
  have H:‖f w‖≤∫ ξ,‖G ξ‖ ∂torusMeasure d:=by
    rw [←actual_product_cauchy f hf R.val R.2.1 R.2.2 w (fun j=>lt_of_le_of_lt (ht j) htR)]
    exact norm_integral_le_integral_norm G
  calc
    _≤ENNReal.ofReal (∫ ξ,‖G ξ‖ ∂torusMeasure d):=ENNReal.ofReal_le_ofReal H
    _=∫⁻ ξ,ENNReal.ofReal ‖G ξ‖ ∂torusMeasure d:=
      ofReal_integral_eq_lintegral_ofReal hGc.norm (ae_of_all _ (fun x=>norm_nonneg _))
    _≤∫⁻ ξ,ENNReal.ofReal K*ENNReal.ofReal ‖f (radialPoint R.val ξ)‖ ∂torusMeasure d:=by
      apply lintegral_mono
      intro ξ
      change ENNReal.ofReal ‖G ξ‖≤ENNReal.ofReal K*ENNReal.ofReal ‖f (radialPoint R.val ξ)‖
      rw [←ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (product_cauchy_norm_bound R.val R.2.1 w t ht htR ξ) (norm_nonneg _)
    _=ENNReal.ofReal K*paperELpNorm (fun ξ=>f (radialPoint R.val ξ)) 1 (torusMeasure d):=by
      rw [lintegral_const_mul _ hfC.measurable.norm.ennreal_ofReal,paperELpNorm_one_eq_lintegral_enorm]
      congr 1
      apply lintegral_congr
      intro ξ
      rw [ofReal_norm]
    _≤ENNReal.ofReal K*paperELpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d):=
      mul_le_mul_right (paperELpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast ENNReal.ofReal_le_ofReal hp) hfC.aestronglyMeasurable) _
    _≤_:=mul_le_mul_right (radial_eLpNorm_le p f R) _

theorem polydisc_member_uniform_radius {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    ∃ t:ℝ,0≤t∧t<1∧∀ j,‖z j‖≤t:=by
  classical
  -- finite maximum, including 0 to handle d=0
  let s:Finset ℝ:=insert 0 (Finset.univ.image (fun j:Fin d=>‖z j‖))
  have hs:s.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  let t':ℝ:=s.max' hs
  refine ⟨t',Finset.le_max' _ _ (Finset.mem_insert_self _ _),?_,?_⟩
  · unfold t'
    have H:=Finset.max'_mem s hs
    rw [Finset.mem_insert,Finset.mem_image] at H
    rcases H with H|⟨j,_,H⟩
    · rw [H];norm_num
    · rw [←H];exact hz j
  · intro j
    exact Finset.le_max' s _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))

theorem hardyENorm_zero_eval {d:ℕ} {p:ℝ} (hp:1≤p) (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hzero:hardyENorm d p f=0):
    ∀ z∈polydisc d 1,f z=0:=by
  intro z hz
  obtain ⟨t,ht0,ht1,ht⟩:=polydisc_member_uniform_radius z hz
  let R:HardyRadius:=⟨(1+t)/2,by constructor<;>linarith⟩
  have H:=hardy_eval_bound hp f hf R z t ht (by change t<(1+t)/2;linarith)
  rw [hzero,mul_zero] at H
  have he:ENNReal.ofReal ‖f z‖=0:=le_antisymm H (by positivity)
  exact norm_eq_zero.mp ((ENNReal.ofReal_eq_zero.mp he).antisymm (norm_nonneg _))
end
end R466

end

/-! ## R466.ActualHardyBanach -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem PolydiscAnalytic.zero (d:ℕ):PolydiscAnalytic (0:(Fin d→ℂ)→ℂ):=
  ⟨continuousOn_const,fun z hz j=>differentiableOn_const _⟩

theorem PolydiscAnalytic.add {d:ℕ} {f g:(Fin d→ℂ)→ℂ}
    (hf:PolydiscAnalytic f) (hg:PolydiscAnalytic g):PolydiscAnalytic (f+g):=
  ⟨hf.1.add hg.1,fun z hz j=>(hf.2 z hz j).add (hg.2 z hz j)⟩
theorem PolydiscAnalytic.smul {d:ℕ} {f:(Fin d→ℂ)→ℂ}
    (hf:PolydiscAnalytic f) (a:ℂ):PolydiscAnalytic (a•f):=
  ⟨hf.1.const_smul a,fun z hz j=>(hf.2 z hz j).const_smul a⟩
theorem PolydiscAnalytic.neg {d:ℕ} {f:(Fin d→ℂ)→ℂ}
    (hf:PolydiscAnalytic f):PolydiscAnalytic (-f):=
  ⟨hf.1.neg,fun z hz j=>(hf.2 z hz j).neg⟩

theorem hardyENorm_smul {d:ℕ} (p:ℝ) (a:ℂ) (f:(Fin d→ℂ)→ℂ):
    hardyENorm d p (a•f)=ENNReal.ofReal ‖a‖*hardyENorm d p f:=by
  unfold hardyENorm
  rw [ENNReal.mul_iSup]
  congr 1
  funext R
  rw [ofReal_norm]
  exact paperELpNorm_const_smul a (fun ξ=>f (radialPoint R.val ξ)) _ _

/-- Actual finite Hardy-norm separately analytic functions on the open disk.
Outside the open domain we choose zero extension solely for unique representatives. -/
def hardySubmodule (d:ℕ) (p:ℝ) [Fact (1≤p)]:Submodule ℂ ((Fin d→ℂ)→ℂ) where
  carrier:={f|PolydiscAnalytic f ∧ hardyENorm d p f≠∞ ∧ ∀ z∉polydisc d 1,f z=0}
  zero_mem':=⟨PolydiscAnalytic.zero d,by rw [hardyENorm_zero];exact ENNReal.zero_ne_top,fun z hz=>rfl⟩
  add_mem':=by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,?_,fun z hz=>by change f z+g z=0;rw [hf.2.2 z hz,hg.2.2 z hz,add_zero]⟩
    exact ne_of_lt ((hardyENorm_add_le Fact.out f g hf.1 hg.1).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf.2.1,lt_top_iff_ne_top.mpr hg.2.1⟩))
  smul_mem':=by
    intro a f hf
    refine ⟨hf.1.smul a,?_,fun z hz=>by change a•f z=0;rw [hf.2.2 z hz,smul_zero]⟩
    rw [hardyENorm_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.1

def HardySpace (d:ℕ) (p:ℝ) [Fact (1≤p)]:Type:=↥(hardySubmodule d p)

variable {d:ℕ} {p:ℝ} [Fact (1≤p)]
instance hardyAddCommGroup:AddCommGroup (HardySpace d p):=
  inferInstanceAs (AddCommGroup ↥(hardySubmodule d p))
instance hardyModule:Module ℂ (HardySpace d p):=
  inferInstanceAs (Module ℂ ↥(hardySubmodule d p))

def HardySpace.val (f:HardySpace d p):(Fin d→ℂ)→ℂ:=
  (show ↥(hardySubmodule d p) from f).val
theorem HardySpace.property (f:HardySpace d p):PolydiscAnalytic f.val ∧ hardyENorm d p f.val≠∞ ∧
    ∀ z∉polydisc d 1,f.val z=0:=
  (show ↥(hardySubmodule d p) from f).property

def hardyGroupNorm : AddGroupNorm (HardySpace d p) where
  toFun f:=(hardyENorm d p f.val).toReal
  map_zero':=by change (hardyENorm d p 0).toReal=0;rw [hardyENorm_zero,ENNReal.toReal_zero]
  add_le':=by
    intro f g
    change (hardyENorm d p (f.val+g.val)).toReal≤_
    have h:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.property.2.1,g.property.2.1⟩)
      (hardyENorm_add_le Fact.out f.val g.val f.property.1 g.property.1)
    rw [ENNReal.toReal_add f.property.2.1 g.property.2.1] at h
    exact h
  neg':=fun f=>by change (hardyENorm d p (-f.val)).toReal=_;rw [hardyENorm_neg]
  eq_zero_of_map_eq_zero':=by
    intro f hf
    have H:hardyENorm d p f.val=0:=(ENNReal.toReal_eq_zero_iff _).mp hf |>.resolve_right f.property.2.1
    change (show ↥(hardySubmodule d p) from f)=(0:↥(hardySubmodule d p))
    apply Subtype.ext
    funext z
    by_cases hz:z∈polydisc d 1
    · exact hardyENorm_zero_eval Fact.out _ f.property.1 H z hz
    · exact f.property.2.2 z hz

instance hardyNormedGroup:NormedAddCommGroup (HardySpace d p):=
  hardyGroupNorm.toNormedAddCommGroup

theorem hardyNorm_def (f:HardySpace d p):‖f‖=(hardyENorm d p f.val).toReal:=rfl
theorem hardyNorm_ennreal (f:HardySpace d p):ENNReal.ofReal ‖f‖=hardyENorm d p f.val:=
  ENNReal.ofReal_toReal f.property.2.1

instance hardyNormedSpace:NormedSpace ℂ (HardySpace d p):=by
  constructor
  intro a f
  change (hardyENorm d p (a•f.val)).toReal≤‖a‖*(hardyENorm d p f.val).toReal
  rw [hardyENorm_smul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)]

theorem hardy_eval_real_bound (f:HardySpace d p) (R:HardyRadius) (z:Fin d→ℂ)
    (t:ℝ) (ht:∀ j,‖z j‖≤t) (htR:t<R.val):
    ‖f.val z‖≤(1/(1-t/R.val))^d*‖f‖:=by
  have H:=hardy_eval_bound (Fact.out : 1≤p) f.val f.property.1 R z t ht htR
  rw [←hardyNorm_ennreal f,←ENNReal.ofReal_mul (pow_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_one R.2.1).mpr htR.le))) _)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_one R.2.1).mpr htR.le))) _) (norm_nonneg _))).mp H

/-- Actual evaluation is a continuous linear map for every node of the polydisc. -/
def hardyEvaluation (z:Fin d→ℂ) (hz:z∈polydisc d 1):HardySpace d p→L[ℂ]ℂ:=by
  let L:HardySpace d p→ₗ[ℂ]ℂ:=
    { toFun:=fun f=>f.val z
      map_add':=fun f g=>rfl
      map_smul':=fun a f=>rfl }
  let t:=Classical.choose (polydisc_member_uniform_radius z hz)
  have ht0:0≤t:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).1
  have ht1:t<1:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).2.1
  have ht:∀ j,‖z j‖≤t:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).2.2
  let R:HardyRadius:=⟨(1+t)/2,by constructor<;>linarith⟩
  exact L.mkContinuous ((1/(1-t/R.val))^d) (fun f=>hardy_eval_real_bound f R z t ht (by change t<(1+t)/2;linarith))

theorem hardyEvaluation_apply (z:Fin d→ℂ) (hz:z∈polydisc d 1) (f:HardySpace d p):
    hardyEvaluation z hz f=f.val z:=rfl
theorem polydisc_isOpen (d:ℕ) (r:ℝ):IsOpen (polydisc d r):=by
  have H:polydisc d r=⋂ j∈(Finset.univ:Finset (Fin d)),{z:Fin d→ℂ|‖z j‖<r}:=by ext z;simp [polydisc]
  rw [H]
  exact isOpen_biInter_finset (fun j _=>isOpen_lt ((continuous_apply j).norm) continuous_const)

theorem polydisc_update_continuous (z:Fin d→ℂ) (j:Fin d):
    Continuous (fun w:ℂ=>Function.update z j w):=by
  apply continuous_pi
  intro i
  by_cases h:i=j
  · subst i
    simp only [Function.update_self]
    fun_prop
  · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _:ℂ=>z i))

theorem hardy_cauchy_uniform_on_small (u:ℕ→HardySpace d p) (hu:CauchySeq u)
    (r:ℝ) (hr:0≤r) (hr1:r<1) (ε:ℝ) (hε:0<ε):
    ∃ N:ℕ,∀ m≥N,∀ n≥N,∀ z∈closedPolydisc d r,dist ((u m).val z) ((u n).val z)<ε:=by
  let R:HardyRadius:=⟨(1+r)/2,by constructor<;>linarith⟩
  have hrR:r<R.val:=by change r<(1+r)/2;linarith
  let K:ℝ:=(1/(1-r/R.val))^d
  have hK:0<K:=pow_pos (one_div_pos.mpr (sub_pos.mpr ((div_lt_one R.2.1).mpr hrR))) _
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hu (ε/K) (div_pos hε hK)
  refine ⟨N,?_⟩
  intro m hm n hn z hz
  have H:=hardy_eval_real_bound (u m-u n) R z r hz hrR
  change ‖(u m).val z-(u n).val z‖≤K*‖u m-u n‖ at H
  rw [←dist_eq_norm,←dist_eq_norm] at H
  have H':K*dist (u m) (u n)<ε:=by
    have E:=hN m hm n hn
    have E':dist (u m) (u n)*K<ε:=(lt_div_iff₀ hK).mp E
    rwa [mul_comm] at E'
  exact H.trans_lt H'

theorem hardy_cauchy_pointwise (u:ℕ→HardySpace d p) (hu:CauchySeq u) (z:Fin d→ℂ):
    CauchySeq (fun n=>(u n).val z):=by
  by_cases hz:z∈polydisc d 1
  · obtain ⟨r,hr,hr1,hzr⟩:=polydisc_member_uniform_radius z hz
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=hardy_cauchy_uniform_on_small u hu r hr hr1 ε hε
    exact ⟨N,fun m hm n hn=>hN m hm n hn z hzr⟩
  · have H:∀ n,(u n).val z=0:=fun n=>(u n).property.2.2 z hz
    simp [H,cauchySeq_const]

theorem hardy_cauchy_locally_uniform (u:ℕ→HardySpace d p) (hu:CauchySeq u)
    (f:(Fin d→ℂ)→ℂ) (hf:∀ z,Tendsto (fun n=>(u n).val z) atTop (nhds (f z))):
    TendstoLocallyUniformlyOn (fun n=>(u n).val) f atTop (polydisc d 1):=by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  obtain ⟨t,ht0,ht1,ht⟩:=polydisc_member_uniform_radius z hz
  let r:ℝ:=(1+t)/2
  have hr:0≤r:=by unfold r;linarith
  have hr1:r<1:=by unfold r;linarith
  have hzr:z∈polydisc d r:=fun j=>lt_of_le_of_lt (ht j) (by unfold r;linarith)
  refine ⟨polydisc d r,mem_nhdsWithin_of_mem_nhds ((polydisc_isOpen d r).mem_nhds hzr),?_⟩
  obtain ⟨N,hN⟩:=hardy_cauchy_uniform_on_small u hu r hr hr1 (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y hy
  have hy':y∈closedPolydisc d r:=fun j=>(hy j).le
  have Hlim: Tendsto (fun m=>dist ((u m).val y) ((u n).val y)) atTop (nhds (dist (f y) ((u n).val y))):=
    (hf y).dist tendsto_const_nhds
  have Hbd:dist (f y) ((u n).val y)≤ε/2:=le_of_tendsto Hlim (by
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN m hm n hn y hy').le)
  exact lt_of_le_of_lt Hbd (by linarith)

theorem hardy_locally_uniform_analytic (u:ℕ→HardySpace d p) (f:(Fin d→ℂ)→ℂ)
    (hf:TendstoLocallyUniformlyOn (fun n=>(u n).val) f atTop (polydisc d 1)):
    PolydiscAnalytic f:=by
  refine ⟨hf.continuousOn (Eventually.of_forall (fun n=>(u n).property.1.1)).frequently,?_⟩
  intro z hz j
  let g:ℂ→Fin d→ℂ:=fun w=>Function.update z j w
  have hg:MapsTo g (ball 0 1) (polydisc d 1):=by
    intro w hw i
    have hw':‖w‖<1:=by simpa [dist_zero_right] using hw
    by_cases h:i=j
    · subst i
      simpa only [g,Function.update_self] using hw'
    · simpa only [g,Function.update_of_ne h] using hz i
  exact (hf.comp g hg (polydisc_update_continuous z j).continuousOn).differentiableOn
    (Eventually.of_forall (fun n=>(u n).property.1.2 z hz j)) isOpen_ball

theorem hardy_cauchy_limit_norm (u:ℕ→HardySpace d p) (hu:CauchySeq u)
    (f:(Fin d→ℂ)→ℂ) (hf:∀ z,Tendsto (fun n=>(u n).val z) atTop (nhds (f z)))
    (ε:ℝ) (hε:0<ε):
    ∃ N:ℕ,∀ n≥N,hardyENorm d p ((u n).val-f)≤ENNReal.ofReal ε:=by
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hu ε hε
  refine ⟨N,?_⟩
  intro n hn
  apply iSup_le
  intro R
  have Hmeas:∀ m:ℕ,AEStronglyMeasurable
      (fun ξ:Fin d→Torus1=>(u n).val (radialPoint R.val ξ)-(u m).val (radialPoint R.val ξ)) (torusMeasure d):=
    fun m=>((radialFunction_continuous (u n).val (u n).property.1 _ R.2.1.le R.2.2).sub
      (radialFunction_continuous (u m).val (u m).property.1 _ R.2.1.le R.2.2)).aestronglyMeasurable
  have Hlim:∀ᵐ ξ:Fin d→Torus1 ∂torusMeasure d,Tendsto
      (fun m:ℕ=>(u n).val (radialPoint R.val ξ)-(u m).val (radialPoint R.val ξ))
      atTop (nhds ((u n).val (radialPoint R.val ξ)-f (radialPoint R.val ξ))) :=
    ae_of_all _ (fun ξ=>tendsto_const_nhds.sub (hf _))
  have H:=paperELpNorm_lim_le_liminf_eLpNorm (p:=ENNReal.ofReal p) Hmeas (fun ξ => (u n).val (radialPoint R.val ξ) - f (radialPoint R.val ξ)) Hlim
  apply H.trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop N] with m hm
  have hb:hardyENorm d p ((u n).val-(u m).val)≤ENNReal.ofReal ε:=by
    rw [←show (u n-u m).val=(u n).val-(u m).val from rfl,←hardyNorm_ennreal]
    exact ENNReal.ofReal_le_ofReal (by rw [←dist_eq_norm];exact (hN n hn m hm).le)
  exact (radial_eLpNorm_le p ((u n).val-(u m).val) R).trans hb

/-- Actual completeness of the Hardy radial norm (for p≥1), via the true
Cauchy formula, locally uniform holomorphic limits, and Fatou. -/
instance hardyCompleteSpace:CompleteSpace (HardySpace d p):=by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have H:∀ z:Fin d→ℂ,∃ a:ℂ,Tendsto (fun n=>(u n).val z) atTop (nhds a):=
    fun z=>cauchySeq_tendsto_of_complete (hardy_cauchy_pointwise u hu z)
  choose f hf using H
  have hfA:PolydiscAnalytic f:=hardy_locally_uniform_analytic u f (hardy_cauchy_locally_uniform u hu f hf)
  have hfZero:∀ z∉polydisc d 1,f z=0:=by
    intro z hz
    have H0:Tendsto (fun n=>(u n).val z) atTop (nhds (0:ℂ)):=tendsto_nhds_of_eventually_eq
      (Eventually.of_forall (fun n=>(u n).property.2.2 z hz))
    exact tendsto_nhds_unique (hf z) H0
  obtain ⟨N,hN⟩:=hardy_cauchy_limit_norm u hu f hf 1 (by norm_num)
  have hdiff:hardyENorm d p ((u N).val-f)≠∞:=ne_of_lt ((hN N le_rfl).trans_lt ENNReal.ofReal_lt_top)
  have hdiffA:PolydiscAnalytic ((u N).val-f):=by
    simpa only [sub_eq_add_neg] using (u N).property.1.add hfA.neg
  have hfFin:hardyENorm d p f≠∞:=by
    have H:=hardyENorm_add_le (Fact.out : 1≤p) (u N).val (-((u N).val-f)) (u N).property.1 hdiffA.neg
    rw [show (u N).val+-((u N).val-f)=f by abel,hardyENorm_neg] at H
    exact ne_of_lt (H.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (u N).property.2.1,lt_top_iff_ne_top.mpr hdiff⟩))
  let F:HardySpace d p:= (show ↥(hardySubmodule d p) from ⟨f,hfA,hfFin,hfZero⟩)
  refine ⟨F,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨M,hM⟩:=hardy_cauchy_limit_norm u hu f hf (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [dist_eq_norm,hardyNorm_def]
  change (hardyENorm d p ((u n).val-f)).toReal<ε
  have Hb:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM n hn)
  rw [ENNReal.toReal_ofReal (by linarith : 0≤ε/2)] at Hb
  linarith
end
end R466

end

/-! ## R466.ActualSimpleInterpolation -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

variable {d:ℕ} {p:ℝ} [Fact (1≤p)] {ι:Type u}

def hardyWeight (z:Fin d→ℂ):ℝ:=∏ j,oneWeight (z j)
theorem hardyWeight_pos (z:Fin d→ℂ) (hz:z∈polydisc d 1):0<hardyWeight z:=
  Finset.prod_pos (fun j _=>oneWeight_pos _ (hz j))
def traceCoordinate (z:Fin d→ℂ) (f:HardySpace d p):ℂ:=
  (↑(hardyWeight z^(1/p)):ℂ)*f.val z

abbrev TraceLp (ι:Type u) (p:ℝ):Type u:=lp (fun _:ι=>ℂ) (ENNReal.ofReal p)
/-- Compatibility with the old subtype projection; the pinned lp is now a bundled structure. -/
abbrev TraceLp.val {ι : Type u} {p : ℝ} (v : TraceLp ι p) : ι → ℂ := v.toFun
theorem TraceLp.property {ι : Type u} {p : ℝ} (v : TraceLp ι p) :
    Memℓp v.val (ENNReal.ofReal p) := v.memℓp
instance traceLp_fact : Fact (1≤ENNReal.ofReal p):=⟨by
  rw [←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Fact.out : 1≤p)⟩

/-- Actual simple interpolation. Crucially, this does NOT assert that every
Hardy function has an l^p trace. -/
def SimplyInterpolating (z:ι→Fin d→ℂ):Prop:=
  ∀ b:TraceLp ι p,∃ f:HardySpace d p,∀ i,b i=traceCoordinate (z i) f

def traceGraph (z:ι→Fin d→ℂ):Submodule ℂ (HardySpace d p×TraceLp ι p) where
  carrier:={v|∀ i,v.2 i=traceCoordinate (z i) v.1}
  zero_mem':=by intro i;change (0:ℂ)=_*0;rw [mul_zero]
  add_mem':=by
    intro a b ha hb i
    change a.2 i+b.2 i=↑(hardyWeight (z i)^(1/p))*(a.1.val (z i)+b.1.val (z i))
    rw [ha i,hb i,traceCoordinate,traceCoordinate,mul_add]
  smul_mem':=by
    intro a v hv i
    change a*v.2 i=↑(hardyWeight (z i)^(1/p))*(a*v.1.val (z i))
    rw [hv i,traceCoordinate]
    ring

theorem traceCoordinate_continuous (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    Continuous (traceCoordinate (p:=p) z):=continuous_const.mul (hardyEvaluation z hz).continuous

theorem traceGraph_isClosed (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1):
    IsClosed (traceGraph (p:=p) z :Set (HardySpace d p×TraceLp ι p)):=by
  have H:(traceGraph (p:=p) z :Set (HardySpace d p×TraceLp ι p))=
      ⋂ i,{v|v.2 i=traceCoordinate (z i) v.1}:=by ext v;simp [traceGraph]
  rw [H]
  apply isClosed_iInter
  intro i
  apply isClosed_eq
  · exact (continuous_apply i).comp (lp.uniformContinuous_coe.continuous.comp continuous_snd)
  · exact (traceCoordinate_continuous (z i) (hz i)).comp continuous_fst

def traceGraphProjection (z:ι→Fin d→ℂ):traceGraph (p:=p) z→L[ℂ]TraceLp ι p:=
  (ContinuousLinearMap.snd ℂ (HardySpace d p) (TraceLp ι p)).comp (traceGraph z).subtypeL

theorem graphProjection_surjective (z:ι→Fin d→ℂ) (hSI:SimplyInterpolating (p:=p) z):
    Function.Surjective (traceGraphProjection (p:=p) z):=by
  intro b
  obtain ⟨f,hf⟩:=hSI b
  exact ⟨⟨(f,b),hf⟩,rfl⟩

/-- First half of Version 3 Lemma 2.1: actual open-mapping uniform cost
on the graph domain, proved without assuming bounded trace on all H^p. -/
theorem simple_interpolation_uniform_cost (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:SimplyInterpolating (p:=p) z):
    ∃ C:ℝ,0<C ∧ ∀ b:TraceLp ι p,∃ f:HardySpace d p,
      (∀ i,b i=traceCoordinate (z i) f) ∧ ‖f‖≤C*‖b‖:=by
  letI:CompleteSpace ↥(traceGraph (p:=p) z):=(traceGraph_isClosed z hz).completeSpace_coe
  obtain ⟨C,hC,H⟩:=(traceGraphProjection (p:=p) z).exists_preimage_norm_le (graphProjection_surjective z hSI)
  refine ⟨C,hC,?_⟩
  intro b
  obtain ⟨v,hv,hNorm⟩:=H b
  have hv':v.val.2=b:=hv
  refine ⟨v.val.1,?_,(norm_fst_le v.val).trans hNorm⟩
  intro i
  rw [←hv']
  exact v.property i
end
end R466

end

/-! ## R466.ActualDualData -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def dualDatum (q:ℝ) (c:ℂ):ℂ:=c*(↑(‖c‖^(q-2)):ℂ)

theorem holder_exponents {p q:ℝ} (h:p.HolderConjugate q):
    1<p ∧ 1<q ∧ (q-1)*p=q ∧ 1/p+1/q=1:=by
  have hp:1<p:=(Real.holderConjugate_iff.mp h).1
  have hq:1<q:=(Real.holderConjugate_iff.mp h.symm).1
  have H:=h.inv_add_inv_eq_one
  have H':1/p+1/q=1:=by simpa [one_div] using H
  have H'':p+q=p*q:=by
    field_simp [show p≠0 by linarith,show q≠0 by linarith] at H'
    linarith
  exact ⟨hp,hq,by nlinarith,H'⟩

theorem dualDatum_norm (q:ℝ) (hq:1<q) (c:ℂ):‖dualDatum q c‖=‖c‖^(q-1):=by
  by_cases hc:c=0
  · simp [dualDatum,hc,Real.zero_rpow (show q-1≠0 by linarith)]
  · unfold dualDatum
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      mul_comm ‖c‖,←Real.rpow_add_one' (norm_nonneg _) (show q-2+1≠0 by linarith)]
    congr 1
    ring

theorem dualDatum_pair (q:ℝ) (hq:1<q) (c:ℂ):(starRingEnd ℂ) c*dualDatum q c=(↑(‖c‖^q):ℂ):=by
  by_cases hc:c=0
  · simp [dualDatum,hc,Real.zero_rpow (show q≠0 by linarith)]
  · rw [dualDatum,←mul_assoc,Complex.conj_mul']
    rw [←Complex.ofReal_pow,←Complex.ofReal_mul]
    congr 1
    rw [←Real.rpow_natCast,←Real.rpow_add (norm_pos_iff.mpr hc)]
    congr 1
    push_cast
    ring

/-- Finite dual coefficients are genuine l^p data, extended by zeros on
the entire original node index, including every node outside the finite set. -/
def finiteDualData {ι:Type u} (J:Finset ι) (q:ℝ) (c:↥J→ℂ) (i:ι):ℂ:=
  if h:i∈J then dualDatum q (c ⟨i,h⟩) else 0

def finiteDualLp {ι:Type u} (J:Finset ι) {p q:ℝ} (h:p.HolderConjugate q) (c:↥J→ℂ):TraceLp ι p := by
  have hp:= (holder_exponents h).1
  refine ⟨finiteDualData J q c,memℓp_gen ?_⟩
  apply summable_of_ne_finset_zero (s:=J)
  intro i hi
  simp [finiteDualData,hi,ENNReal.toReal_ofReal (by linarith : 0≤p),Real.zero_rpow (by linarith : p≠0)]

theorem finiteDualLp_apply {ι:Type u} (J:Finset ι) {p q:ℝ} (h:p.HolderConjugate q) (c:↥J→ℂ) (i:↥J):
    finiteDualLp J h c i.val=dualDatum q (c i):=by
  change finiteDualData J q c i.val=_
  simp [finiteDualData,i.property]

theorem finiteDualLp_norm {ι:Type u} (J:Finset ι) {p q:ℝ} (h:p.HolderConjugate q) (c:↥J→ℂ)
    [Fact (1≤ENNReal.ofReal p)]:
    ‖finiteDualLp J h c‖=(∑ i:↥J,‖c i‖^q)^(1/p):=by
  obtain ⟨hp,hq,hpq,hinv⟩:=holder_exponents h
  rw [lp.norm_eq_tsum_rpow (show 0<(ENNReal.ofReal p).toReal by rw [ENNReal.toReal_ofReal (by linarith)];linarith),ENNReal.toReal_ofReal (by linarith : 0≤p)]
  congr 1
  rw [tsum_eq_sum (s:=J) (fun i hi=>by
    change ‖finiteDualData J q c i‖^p=0
    simp [finiteDualData,hi,Real.zero_rpow (show p≠0 by linarith)])]
  rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteDualLp_apply,dualDatum_norm q hq,←Real.rpow_mul (norm_nonneg _),hpq]

/-- Cauchy pairing uses radial data, never an assumed boundary limit. -/
def finiteCauchySynthesis {ι:Type u} [Fintype ι] {d:ℕ} (R:ℝ) (z:ι→Fin d→ℂ)
    (a:ι→ℂ) (ξ:Fin d→Torus1):ℂ:=
  ∑ i,a i*(∏ j,cauchyKernel R (z i j) (ξ j))

theorem finiteCauchySynthesis_continuous {ι:Type u} [Fintype ι] {d:ℕ} (R:ℝ) (hR:0<R)
    (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<R) (a:ι→ℂ):
    Continuous (finiteCauchySynthesis R z a):=
  continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_finsetProd _ (fun j _=>
    (cauchyKernel_continuous R hR _ (hz i j)).comp (continuous_apply j))))

theorem actual_finite_cauchy_pair {ι:Type u} [Fintype ι] {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (R:HardyRadius) (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<R.val) (a:ι→ℂ):
    (∫ ξ,finiteCauchySynthesis R.val z a ξ*f (radialPoint R.val ξ) ∂torusMeasure d)=∑ i,a i*f (z i):=by
  unfold finiteCauchySynthesis
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul,actual_product_cauchy f hf _ R.2.1 R.2.2 (z i) (hz i)]
  · intro i hi
    rw [←integrableOn_univ]
    apply ContinuousOn.integrableOn_compact isCompact_univ
    exact (continuous_const.mul (cauchyProduct_integrand_continuous f hf _ R.2.1 R.2.2 _ (hz i))).continuousOn

end
end R466

end

/-! ## R466.ActualDualLimit -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem eLpNorm_real_power {X:Type*} [MeasurableSpace X] (μ:Measure X) (v:X→ℂ)
    (hv:Measurable v) {p:ℝ} (hp:0<p):
    (paperELpNorm v (ENNReal.ofReal p) μ).toReal=(∫ x,‖v x‖^p ∂μ)^(1/p):=by
  rw [paperELpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,←ENNReal.toReal_rpow,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun x=>Real.rpow_nonneg (norm_nonneg _) _)) (hv.norm.pow_const p).aestronglyMeasurable]
  congr 2
  apply lintegral_congr
  intro x
  rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem hardy_radial_norm_power_le {d:ℕ} {p:ℝ} [Fact (1≤p)] (f:HardySpace d p) (R:HardyRadius):
    (∫ ξ,‖f.val (radialPoint R.val ξ)‖^p ∂torusMeasure d)^(1/p)≤‖f‖:=by
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  rw [←eLpNorm_real_power _ _ (radialFunction_continuous f.val f.property.1 R.val R.2.1.le R.2.2).measurable hp]
  exact ENNReal.toReal_mono f.property.2.1 (radial_eLpNorm_le p f.val R)

theorem actual_finite_cauchy_holder {ι:Type u} [Fintype ι] {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (f:HardySpace d p) (R:HardyRadius)
    (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<R.val) (a:ι→ℂ):
    ‖∑ i,a i*f.val (z i)‖≤‖f‖*
      (∫ ξ,‖finiteCauchySynthesis R.val z a ξ‖^q ∂torusMeasure d)^(1/q):=by
  let G:=finiteCauchySynthesis R.val z a
  let F:=fun ξ:Fin d→Torus1=>f.val (radialPoint R.val ξ)
  have hG:Continuous G:=finiteCauchySynthesis_continuous _ R.2.1 z hz a
  have hF:Continuous F:=radialFunction_continuous _ f.property.1 _ R.2.1.le R.2.2
  have hGmem:MemLp (fun x=>‖G x‖) (ENNReal.ofReal q) (torusMeasure d):=
    hG.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFmem:MemLp (fun x=>‖F x‖) (ENNReal.ofReal p) (torusMeasure d):=
    hF.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←actual_finite_cauchy_pair f.val f.property.1 R z hz a]
  calc
    _≤∫ ξ,‖G ξ*F ξ‖ ∂torusMeasure d:=norm_integral_le_integral_norm _
    _=∫ ξ,‖F ξ‖*‖G ξ‖ ∂torusMeasure d:=by simp [norm_mul,mul_comm]
    _≤(∫ ξ,‖F ξ‖^p ∂torusMeasure d)^(1/p)*(∫ ξ,‖G ξ‖^q ∂torusMeasure d)^(1/q):=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ (fun _=>norm_nonneg _)) (ae_of_all _ (fun _=>norm_nonneg _)) hFmem hGmem
    _≤_:=mul_le_mul_of_nonneg_right (hardy_radial_norm_power_le f R)
      (Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _)

theorem finite_nodes_radius {ι:Type u} [Fintype ι] {d:ℕ} (z:ι→Fin d→ℂ)
    (hz:∀ i j,‖z i j‖<1):∃ t:ℝ,0≤t∧t<1∧∀ i j,‖z i j‖≤t:=by
  classical
  let s:Finset ℝ:=insert 0 (Finset.univ.image (fun ij:ι×Fin d=>‖z ij.1 ij.2‖))
  have hs:s.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  refine ⟨s.max' hs,Finset.le_max' s _ (Finset.mem_insert_self _ _),?_,?_⟩
  · have H:=Finset.max'_mem s hs
    rw [Finset.mem_insert,Finset.mem_image] at H
    rcases H with H|⟨⟨i,j⟩,_,H⟩
    · rw [H];norm_num
    · rw [←H];exact hz i j
  · intro i j
    exact Finset.le_max' s _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))

def approachingRadius (t:ℝ) (n:ℕ):ℝ:=1-(1-t)*(1/((n:ℝ)+1))/2

theorem approachingRadius_bounds (t:ℝ) (ht:0≤t) (ht1:t<1) (n:ℕ):
    0<approachingRadius t n ∧ approachingRadius t n<1 ∧ (1+t)/2≤approachingRadius t n := by
  have H:0<1/((n:ℝ)+1):=one_div_pos.mpr (by positivity)
  have H':1/((n:ℝ)+1)≤1:=(div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n : 0≤(n:ℝ))])
  have hL:=mul_le_mul_of_nonneg_left H' (show 0≤1-t by linarith)
  have hP:=mul_pos (show 0<1-t by linarith) H
  unfold approachingRadius
  constructor
  · linarith
  constructor
  · linarith
  · linarith

theorem approachingRadius_tendsto (t:ℝ):Tendsto (approachingRadius t) atTop (nhds 1):=by
  have H:=((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1-t)).div_const 2).const_sub 1
  change Tendsto (fun n:ℕ=>1-(1-t)*(1/((n:ℝ)+1))/2) atTop (nhds 1)
  simpa [one_div] using H

theorem finiteCauchy_radius_continuousAt {ι:Type u} [Fintype ι] {d:ℕ}
    (z:ι→Fin d→ℂ) (a:ι→ℂ) (ξ:Fin d→Torus1) (t:ℝ) (ht:0≤t) (ht1:t<1)
    (hz:∀ i j,‖z i j‖≤t):
    ContinuousAt (fun r:ℝ=>finiteCauchySynthesis r z a ξ) 1:=by
  have H:ContinuousOn (fun r:ℝ=>finiteCauchySynthesis r z a ξ) (Ioi t):=by
    apply continuousOn_finsetSum
    intro i hi
    apply continuousOn_const.mul
    apply continuousOn_finsetProd
    intro j hj
    unfold cauchyKernel
    apply ContinuousOn.inv₀
    · exact continuousOn_const.sub ((continuousOn_const.div Complex.continuous_ofReal.continuousOn
        (fun r hr=>Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt ht hr)))).mul continuousOn_const)
    · intro r hr
      exact cauchyKernel_den_ne_zero r (lt_of_le_of_lt ht hr) _ (lt_of_le_of_lt (hz i j) hr) _
  exact H.continuousAt (Ioi_mem_nhds ht1)

theorem finiteCauchy_norm_uniform {ι:Type u} [Fintype ι] {d:ℕ}
    (z:ι→Fin d→ℂ) (a:ι→ℂ) (ξ:Fin d→Torus1) (t:ℝ) (ht:0≤t) (ht1:t<1) (hz:∀ i j,‖z i j‖≤t)
    (n:ℕ):
    ‖finiteCauchySynthesis (approachingRadius t n) z a ξ‖≤
      (∑ i,‖a i‖)*(2/(1-t))^d:=by
  let R:=approachingRadius t n
  obtain ⟨hR,hR1,hRb⟩:=approachingRadius_bounds t ht ht1 n
  have htR:t<R:=by change t<approachingRadius t n; linarith
  have hC:1/(1-t/R)≤2/(1-t):=by
    have H: (1-t)/2≤1-t/R:=by
      -- multiply by R and use R≤1
      have H':R-t≥(1-t)/2:=by linarith
      have H'':((1-t)/2)*R≤(1-t)/2:=by nlinarith
      have H''':((1-t)/2)*R≤(1-t/R)*R:=by
        rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
        linarith
      exact le_of_mul_le_mul_right H''' hR
    have hP:0<1-t/R:=sub_pos.mpr ((div_lt_one hR).mpr htR)
    have hP':0<(1-t)/2:=by linarith
    have h:= (inv_le_inv₀ hP hP').mpr H
    calc
      _=(1-t/R)⁻¹:=one_div _
      _≤_:=h
      _=_:=by field_simp [show 1-t≠0 by linarith]
  unfold finiteCauchySynthesis
  calc
    _≤∑ i,‖a i*∏ j,cauchyKernel R (z i j) (ξ j)‖:=norm_sum_le _ _
    _≤∑ i,‖a i‖*(2/(1-t))^d:=by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (product_cauchy_norm_bound R hR (z i) t (hz i) htR ξ).trans
        (pow_le_pow_left₀ (one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_one hR).mpr htR.le))) hC _)
    _=_:=by rw [Finset.sum_mul]

/-- Genuine dominated-convergence passage to radius one for every finite synthesis. -/
theorem finiteCauchy_integral_tendsto {ι:Type u} [Fintype ι] {d:ℕ} (q:ℝ) (hq:0<q)
    (z:ι→Fin d→ℂ) (a:ι→ℂ) (t:ℝ) (ht:0≤t) (ht1:t<1) (hz:∀ i j,‖z i j‖≤t):
    Tendsto (fun n=>∫ ξ,‖finiteCauchySynthesis (approachingRadius t n) z a ξ‖^q ∂torusMeasure d)
      atTop (nhds (∫ ξ,‖finiteCauchySynthesis 1 z a ξ‖^q ∂torusMeasure d)):=by
  let K:=((∑ i,‖a i‖)*(2/(1-t))^d)^q
  apply tendsto_integral_of_dominated_convergence (fun _=>K)
  · intro n
    obtain ⟨hR,hR1,hRb⟩:=approachingRadius_bounds t ht ht1 n
    exact ((finiteCauchySynthesis_continuous _ hR z (fun i j=>lt_of_le_of_lt (hz i j) (by linarith)) a).norm.rpow_const
      (fun _=>Or.inr hq.le)).aestronglyMeasurable
  · exact integrable_const K
  · intro n
    exact ae_of_all _ (fun ξ=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (finiteCauchy_norm_uniform z a ξ t ht ht1 hz n) hq.le)
  · exact ae_of_all _ (fun ξ=>
      (((finiteCauchy_radius_continuousAt z a ξ t ht ht1 hz).tendsto.comp (approachingRadius_tendsto t)).norm.rpow_const (Or.inr hq.le)))
end
end R466

end

/-! ## R466.ActualSynthesis -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def szegoKernel {d:ℕ} (z:Fin d→ℂ) (ξ:Fin d→Torus1):ℂ:=
  ∏ j,(1-(starRingEnd ℂ) (z j)*circlePoint (ξ j))⁻¹

theorem conj_one_szego (w:ℂ) (ξ:Torus1):
    (starRingEnd ℂ) ((1-(starRingEnd ℂ) w*circlePoint ξ)⁻¹)=cauchyKernel 1 w ξ:=by
  simp [cauchyKernel]

theorem conj_szegoKernel {d:ℕ} (z:Fin d→ℂ) (ξ:Fin d→Torus1):
    (starRingEnd ℂ) (szegoKernel z ξ)=∏ j,cauchyKernel 1 (z j) (ξ j):=by
  rw [szegoKernel,map_prod]
  exact Finset.prod_congr rfl (fun j _=>conj_one_szego (z j) (ξ j))

def finiteSzegoSynthesis {ι:Type u} [Fintype ι] {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ)
    (c:ι→ℂ) (ξ:Fin d→Torus1):ℂ:=
  ∑ i,c i*(↑(hardyWeight (z i)^(1/p)):ℂ)*szegoKernel (z i) ξ

theorem finiteCauchySzego_conj {ι:Type u} [Fintype ι] {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ)
    (c:ι→ℂ) (ξ:Fin d→Torus1):
    finiteCauchySynthesis 1 z (fun i=>(starRingEnd ℂ) (c i)*(↑(hardyWeight (z i)^(1/p)):ℂ)) ξ=
      (starRingEnd ℂ) (finiteSzegoSynthesis p z c ξ):=by
  rw [finiteCauchySynthesis,finiteSzegoSynthesis,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,Complex.conj_ofReal,conj_szegoKernel]

/-- Version 3 Lemma 2.1 full finite lower-synthesis estimate, from actual
uniform interpolation cost. True radial Cauchy followed by DCT yields it. -/
theorem uniform_cost_synthesis_lower {ι:Type u} {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ) (hC:0<C)
    (hcost:∀ b:TraceLp ι p,∃ f:HardySpace d p,(∀ i,b i=traceCoordinate (z i) f) ∧ ‖f‖≤C*‖b‖)
    (J:Finset ι) (c:↥J→ℂ):
    C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
      (∫ ξ,‖finiteSzegoSynthesis p (fun i:↥J=>z i.val) c ξ‖^q ∂torusMeasure d)^(1/q):=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  let S:ℝ:=∑ i:↥J,‖c i‖^q
  have hS0:0≤S:=Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hS:S=0
  · rw [show (∑ i:↥J,‖c i‖^q)=0 from hS,Real.zero_rpow (by positivity),mul_zero]
    exact Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _
  · have hSpos:0<S:=lt_of_le_of_ne hS0 (Ne.symm hS)
    let b:=finiteDualLp J hpq c
    obtain ⟨f,hf,hfNorm⟩:=hcost b
    have hfN:‖f‖≤C*S^(1/p):=hfNorm.trans_eq (by congr 1;exact finiteDualLp_norm J hpq c)
    let a:↥J→ℂ:=fun i=>(starRingEnd ℂ) (c i)*(↑(hardyWeight (z i.val)^(1/p)):ℂ)
    have hpair:∑ i:↥J,a i*f.val (z i.val)=(↑S:ℂ):=by
      unfold a S
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,←show traceCoordinate (z i.val) f=(↑(hardyWeight (z i.val)^(1/p)):ℂ)*f.val (z i.val) from rfl,
        ←hf i.val,finiteDualLp_apply,dualDatum_pair q hq]
    obtain ⟨t,ht,ht1,hzt⟩:=finite_nodes_radius (fun i:↥J=>z i.val) (fun i j=>hz i.val j)
    have H:∀ n:ℕ,S≤C*S^(1/p)*
      (∫ ξ,‖finiteCauchySynthesis (approachingRadius t n) (fun i:↥J=>z i.val) a ξ‖^q ∂torusMeasure d)^(1/q):=by
      intro n
      obtain ⟨hR,hR1,hRb⟩:=approachingRadius_bounds t ht ht1 n
      let R:HardyRadius:=⟨approachingRadius t n,hR,hR1⟩
      have hBound:=actual_finite_cauchy_holder hpq f R (fun i:↥J=>z i.val)
        (fun i j=>lt_of_le_of_lt (hzt i j) (by change t<approachingRadius t n;linarith)) a
      rw [hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS0] at hBound
      exact hBound.trans (mul_le_mul_of_nonneg_right hfN
        (Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _))
    have Hlim:=((finiteCauchy_integral_tendsto q (by linarith) (fun i:↥J=>z i.val) a t ht ht1 hzt).rpow_const
      (p:=1/q) (Or.inr (by positivity))).const_mul (C*S^(1/p))
    have Hbound:S≤C*S^(1/p)*(∫ ξ,‖finiteCauchySynthesis 1 (fun i:↥J=>z i.val) a ξ‖^q ∂torusMeasure d)^(1/q):=
      ge_of_tendsto Hlim (Eventually.of_forall H)
    have he:S^(1/p)*S^(1/q)=S:=by rw [←Real.rpow_add hSpos,hInv,Real.rpow_one]
    have hfac:= (le_of_mul_le_mul_left (show S^(1/p)*S^(1/q)≤S^(1/p)*(C*(∫ ξ,‖finiteCauchySynthesis 1 (fun i:↥J=>z i.val) a ξ‖^q ∂torusMeasure d)^(1/q)) by
      rw [he,←mul_assoc,mul_comm (S^(1/p)) C];exact Hbound) (Real.rpow_pos_of_pos hSpos _))
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm]
    convert hfac using 2
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    unfold a
    rw [finiteCauchySzego_conj,Complex.norm_conj]

/-- Complete actual analytic lower synthesis from the original simple-interpolation
premise, including arbitrary complex coefficients on each finite subset. -/
theorem simple_interpolation_synthesis_lower {ι:Type u} {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:SimplyInterpolating (p:=p) z):
    ∃ C:ℝ,0<C ∧
      ∀ (J:Finset ι) (c:↥J→ℂ),
        C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
          (∫ ξ,‖finiteSzegoSynthesis p (fun i:↥J=>z i.val) c ξ‖^q ∂torusMeasure d)^(1/q):=by
  obtain ⟨C,hC,hcost⟩:=simple_interpolation_uniform_cost z hz hSI
  exact ⟨C,hC,uniform_cost_synthesis_lower hpq z hz C hC hcost⟩

theorem hardyNormalized_eq_weight_szego {d:ℕ} (z:Fin d→ℂ) (ξ:Fin d→Torus1):
    hardyNormalizedKernel z ξ=(↑(hardyWeight z):ℂ)*szegoKernel z ξ:=by
  unfold hardyNormalizedKernel hardyWeight szegoKernel
  simp only [oneNormalizedKernel,div_eq_mul_inv,oneWeight,Finset.prod_mul_distrib,Complex.ofReal_prod]

theorem signed_coeff_norm_power {ι:Type u} {d:ℕ} (q:ℝ) (hq:0<q) (z:ι→Fin d→ℂ)
    (hz:∀ i,z i∈polydisc d 1) (ε:SignFamily ι) (i:ι):
    ‖(↑(signValue ε i):ℂ)*(↑(hardyWeight (z i)^(1/q)):ℂ)‖^q=hardyWeight (z i):=by
  have hsign:‖(↑(signValue ε i):ℂ)‖=1:=by rw [Complex.norm_real,Real.norm_eq_abs];unfold signValue;split<;>norm_num
  rw [norm_mul,hsign,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Real.rpow_nonneg (hardyWeight_pos _ (hz i)).le _),←Real.rpow_mul (hardyWeight_pos _ (hz i)).le,
    one_div_mul_cancel hq.ne',Real.rpow_one]

theorem signed_synthesis_from_dual {ι:Type u} [Fintype ι] {d:ℕ} {p q:ℝ}
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (ε:SignFamily ι)
    (ξ:Fin d→Torus1):
    finiteSzegoSynthesis p z (fun i=>(↑(signValue ε i):ℂ)*(↑(hardyWeight (z i)^(1/q)):ℂ)) ξ=
      signedSynthesis (fun i=>hardyNormalizedKernel (z i) ξ) ε:=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  rw [finiteSzegoSynthesis,signedSynthesis]
  apply Finset.sum_congr rfl
  intro i _
  rw [hardyNormalized_eq_weight_szego]
  have H: (↑(hardyWeight (z i)^(1/q)):ℂ)*(↑(hardyWeight (z i)^(1/p)):ℂ)=(↑(hardyWeight (z i)):ℂ):=by
    rw [←Complex.ofReal_mul,←Real.rpow_add (hardyWeight_pos _ (hz i)),add_comm,hInv,Real.rpow_one]
  rw [mul_assoc (↑(signValue ε i):ℂ),H,mul_assoc]

theorem signAverage_ge_const {κ:Type u} [Fintype κ] (F:SignFamily κ→ℝ) (b:ℝ)
    (h:∀ ε,b≤F ε):b≤signAverage F:=by
  unfold signAverage
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm,←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  exact Finset.sum_le_sum (fun ε _=>h ε)

/-- Original signed synthesis needed for actual kernel packing. -/
theorem hardy_signed_lower_from_dual {ι:Type u} {d:ℕ} {p q:ℝ}
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ) (hC:0<C)
    (hDual:∀ (J:Finset ι) (c:↥J→ℂ),
      C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
        (∫ ξ,‖finiteSzegoSynthesis p (fun i:↥J=>z i.val) c ξ‖^q ∂torusMeasure d)^(1/q))
    (J:Finset ι):
    C^(-q)*(∑ i:↥J,hardyWeight (z i.val))≤signAverage
      (fun ε=>∫ ξ,‖signedSynthesis (fun i:↥J=>hardyNormalizedKernel (z i.val) ξ) ε‖^q ∂torusMeasure d):=by
  have hq:0<q:=by linarith [(holder_exponents hpq).2.1]
  have hpoint:∀ ε:SignFamily ↥J,C^(-q)*(∑ i:↥J,hardyWeight (z i.val))≤
      ∫ ξ,‖signedSynthesis (fun i:↥J=>hardyNormalizedKernel (z i.val) ξ) ε‖^q ∂torusMeasure d:=by
    intro ε
    have H:=hDual J (fun i=>(↑(signValue ε i):ℂ)*(↑(hardyWeight (z i.val)^(1/q)):ℂ))
    simp only [signed_coeff_norm_power q hq (fun i:↥J=>z i.val) (fun i=>hz i.val) ε,
      signed_synthesis_from_dual hpq (fun i:↥J=>z i.val) (fun i=>hz i.val) ε] at H
    have hA:0≤∑ i:↥J,hardyWeight (z i.val):=Finset.sum_nonneg (fun i _=>(hardyWeight_pos _ (hz i.val)).le)
    have H':=(Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA _)) H hq.le)
    rw [Real.mul_rpow (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA _),Real.inv_rpow hC.le,←Real.rpow_neg hC.le,
      ←Real.rpow_mul hA,one_div_mul_cancel hq.ne',Real.rpow_one,
      ←Real.rpow_mul (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)),one_div_mul_cancel hq.ne',Real.rpow_one] at H'
    exact H'
  exact signAverage_ge_const _ _ hpoint
end
end R466

end

/-! ## R466.ActualHardyPackingFromSI -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem holder_dual_gt2 (p:ℝ) (hp:2<p):
    p.HolderConjugate (p/(p-1)) ∧ 1<p/(p-1) ∧ p/(p-1)<2:=by
  have hp0:0<p:=by linarith
  have hd:0<p-1:=by linarith
  refine ⟨?_,(lt_div_iff₀ hd).mpr (by linarith),(div_lt_iff₀ hd).mpr (by linarith)⟩
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith,?_⟩
  field_simp [hp0.ne',hd.ne'] <;> ring

/-- Genuine SI⇒finite receiver packing for every finite subset of the same
original node family. No assumed trace boundedness or receiver packing. -/
theorem hardySI_receiver_packing {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hSI:SimplyInterpolating (p:=p) z)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j)):
    ∃ N:ℕ,∃ P:ℝ,0<P∧∀ J:Finset ι,
      ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤ENNReal.ofReal P*
        torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)):=by
  let q:=p/(p-1)
  obtain ⟨hpq,hq,hq2⟩:=holder_dual_gt2 p hp
  obtain ⟨C,hC,hDual⟩:=simple_interpolation_synthesis_lower hpq z hz hSI
  have hc:0<C^(-q):=Real.rpow_pos_of_pos hC _
  obtain ⟨N,P,hP,hPack⟩:=hardy_uniform_kernel_packing.{u} d hd hq hq2 hc
  refine ⟨N,P,hP,?_⟩
  intro J
  by_cases hJ:J.Nonempty
  · haveI :Nonempty ↥J:=hJ.coe_sort
    have H:=hPack ↥J (fun i=>z i.val) (fun i j=>hz i.val j) (fun i=>θ i.val) (fun i j=>hθ i.val j)
      (hardy_signed_lower_from_dual hpq z hz C hC hDual J)
    change ENNReal.ofReal (∑ i:↥J,hardyWeight (z i.val))≤ENNReal.ofReal P*
      torusMeasure d (⋃ i:↥J,receiverRectangle N (z i.val) (θ i.val)) at H
    have Hsum:(∑ i:↥J,hardyWeight (z i.val))=(∑ i∈J,hardyWeight (z i)):=by
      change (∑ i∈J.attach,hardyWeight (z i.val))=_
      exact Finset.sum_attach J (fun i=>hardyWeight (z i))
    rw [Hsum] at H
    have He:(⋃ i:↥J,receiverRectangle N (z i.val) (θ i.val))=
        ⋃ i∈J,receiverRectangle N (z i) (θ i):=by ext x;simp
    rw [He] at H
    exact H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

/-- The geometric assertion (1.1) of Theorem 1.1, on the actual normalized
torus, for every open U. The left side is the literal atomic tent mass. -/
theorem hardySI_open_set_carleson {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hSI:SimplyInterpolating (p:=p) z)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j)):
    ∃ K:ℝ≥0∞,K≠∞ ∧ ∀ U:Set (Fin d→Torus1),IsOpen U→
      (∑' i,if nodeInTent U (z i) (θ i) then ENNReal.ofReal (hardyWeight (z i)) else 0)≤K*torusMeasure d U:=by
  obtain ⟨N,P,hP,hPack⟩:=hardySI_receiver_packing hd hp z hz hSI θ hθ
  let K:ℝ≥0∞:=ENNReal.ofReal P*(((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d)^2*(32:ℝ≥0∞)^d
  have hK:K≠∞:=by
    unfold K
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num))))))
      (ENNReal.pow_ne_top (by norm_num))
  refine ⟨K,hK,?_⟩
  intro U hU
  exact all_open_tent_mass N z (fun i j=>hz i j) θ (ENNReal.ofReal P) hPack U hU.measurableSet
end
end R466

end

/-! ## R466.ActualPoisson -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

instance torus1_probability:IsProbabilityMeasure (volume:Measure Torus1):=
  ⟨by rw [AddCircle.measure_univ];norm_num⟩

def poissonKernel (R:ℝ) (w:ℂ) (ξ:Torus1):ℝ:=2*(cauchyKernel R w ξ).re-1

theorem poissonKernel_continuous (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R):
    Continuous (poissonKernel R w):=by
  unfold poissonKernel
  exact (continuous_const.mul (Complex.continuous_re.comp (cauchyKernel_continuous R hR w hw))).sub continuous_const

theorem poissonKernel_formula (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (ξ:Torus1):
    poissonKernel R w ξ=(1-(‖w‖/R)^2)/‖1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)‖^2 :=by
  let v:ℂ:=(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)
  have hv:‖v‖=‖w‖/R:=by unfold v;rw [norm_mul,Complex.norm_conj,circlePoint_norm,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hden:1-v≠0:=cauchyKernel_den_ne_zero R hR w hw ξ
  have hD:0<Complex.normSq (1-v):=Complex.normSq_pos.mpr hden
  change 2*((1-v)⁻¹).re-1=(1-(‖w‖/R)^2)/‖1-v‖^2
  rw [Complex.inv_re,Complex.sq_norm,←hv]
  apply (eq_div_iff (ne_of_gt hD)).mpr
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hD.ne',one_mul]
  have H:Complex.normSq (1-v)=1+‖v‖^2-2*v.re:=by
    rw [Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,one_mul,Complex.conj_re]
  rw [H,Complex.sub_re,Complex.one_re]
  ring

theorem poissonKernel_nonneg (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (ξ:Torus1):
    0≤poissonKernel R w ξ:=by
  rw [poissonKernel_formula R hR w hw ξ]
  apply div_nonneg
  · have H:(‖w‖/R)<1:=(div_lt_one hR).mpr hw
    nlinarith [div_nonneg (norm_nonneg w) hR.le]
  · positivity

theorem poissonKernel_complex (R:ℝ) (w:ℂ) (ξ:Torus1):
    (↑(poissonKernel R w ξ):ℂ)=cauchyKernel R w ξ+(starRingEnd ℂ) (cauchyKernel R w ξ)-1:=by
  rw [Complex.add_conj,poissonKernel,Complex.ofReal_sub,Complex.ofReal_one]

theorem continuous_torus_integrable {E:Type*} [NormedAddCommGroup E] (f:Torus1→E) (hf:Continuous f):
    Integrable f volume:=by
  rw [←integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

/-- Genuine Poisson representation of a holomorphic function inside
its radius-R disk. -/
theorem actual_poisson_holomorphic (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ))=f w:=by
  let F:Torus1→ℂ:=fun ξ=>f ((↑R:ℂ)*circlePoint ξ)
  let K:=cauchyKernel R w
  let g:ℂ→ℂ:=fun z=>(1-(starRingEnd ℂ) (w/(↑R:ℂ))*(z/(↑R:ℂ)))⁻¹*f z
  have hR0:(↑R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
  have hg:DifferentiableOn ℂ g (closedBall 0 R):=by
    apply DifferentiableOn.mul _ hf
    apply DifferentiableOn.inv
    · exact (differentiableOn_const (1:ℂ)).sub ((differentiableOn_const _).mul (differentiableOn_id.div_const _))
    · intro z hz
      have hz':‖z‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
      have H:‖(starRingEnd ℂ) (w/(↑R:ℂ))*(z/(↑R:ℂ))‖<1:=by
        rw [norm_mul,Complex.norm_conj,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
        have H1:‖w‖/R<1:=(div_lt_one hR).mpr hw
        have H2:‖z‖/R≤1:=(div_le_one hR).mpr hz'
        calc
          _≤‖w‖/R*1:=mul_le_mul_of_nonneg_left H2 (div_nonneg (norm_nonneg _) hR.le)
          _<1:=by simpa using H1
      intro he
      have H':=(congrArg norm (sub_eq_zero.mp he))
      rw [norm_one] at H'
      linarith
  have hF:Continuous F:=hf.continuousOn.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
  have hK:Continuous K:=cauchyKernel_continuous R hR w hw
  have hConj:Continuous (fun ξ=>(starRingEnd ℂ) (K ξ)):=Complex.continuous_conj.comp hK
  have H0:(∫ ξ:Torus1,F ξ)=f 0:=by
    have H:=actual_cauchy_szego f R hR 0 (by simpa using hR) hf
    simpa [F] using H
  have H1:(∫ ξ:Torus1,K ξ*F ξ)=f w:=actual_cauchy_szego f R hR w hw hf
  have Hconj:∀ ξ:Torus1,(starRingEnd ℂ) (K ξ)*F ξ=g ((↑R:ℂ)*circlePoint ξ):=by
    intro ξ
    unfold K F cauchyKernel g
    rw [map_inv₀,map_sub,map_one,map_mul,Complex.conj_conj,mul_div_cancel_left₀ _ hR0]
  have H2:(∫ ξ:Torus1,(starRingEnd ℂ) (K ξ)*F ξ)=f 0:=by
    simp only [Hconj]
    have H:=actual_cauchy_szego g R hR 0 (by simpa using hR) hg
    simpa [g] using H
  change (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*F ξ)=_
  simp only [poissonKernel_complex,←show K=cauchyKernel R w from rfl,sub_mul,add_mul,one_mul]
  rw [integral_sub (f:=fun ξ => K ξ * F ξ + (starRingEnd ℂ) (K ξ) * F ξ)
    (g:=F) (continuous_torus_integrable _ ((hK.mul hF).add (hConj.mul hF))) (continuous_torus_integrable _ hF),
    integral_add (f:=fun ξ => K ξ*F ξ) (g:=fun ξ => (starRingEnd ℂ) (K ξ)*F ξ)
      (continuous_torus_integrable _ (hK.mul hF)) (continuous_torus_integrable _ (hConj.mul hF)),H0,H1,H2,add_sub_cancel_right]

theorem actual_poisson_mass (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R):
    (∫ ξ:Torus1,poissonKernel R w ξ)=1:=by
  have H:=actual_poisson_holomorphic (fun _:ℂ=>1) R hR w hw (differentiableOn_const _)
  have HI:=Complex.ofRealCLM.integral_comp_comm (continuous_torus_integrable _ (poissonKernel_continuous R hR w hw))
  change (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ))=(↑(∫ ξ:Torus1,poissonKernel R w ξ):ℂ) at HI
  apply Complex.ofReal_injective
  rw [←HI,Complex.ofReal_one]
  simpa only [mul_one] using H

theorem actual_poisson_realpart (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    (∫ ξ:Torus1,poissonKernel R w ξ*(f ((↑R:ℂ)*circlePoint ξ)).re)=(f w).re:=by
  have hF:Continuous (fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)):=hf.continuousOn.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
  have hI:=Complex.reCLM.integral_comp_comm (continuous_torus_integrable
    (fun ξ:Torus1=>(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ))
    ((Complex.continuous_ofReal.comp (poissonKernel_continuous R hR w hw)).mul hF))
  change (∫ ξ:Torus1,((↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).re)=
    (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).re at hI
  rw [actual_poisson_holomorphic f R hR w hw hf] at hI
  simpa [Complex.mul_re] using hI
end
end R466

end

/-! ## R466.ActualOuterApprox -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem fourier_nat_as_circlePoint_pow (n:ℕ) (ξ:Torus1):
    AddCircle.fourier (T:=1) (↑n:ℤ) ξ=(circlePoint ξ)^n:=by
  induction n with
  | zero=>simp [AddCircle.fourier_zero]
  | succ n ih=>rw [Nat.cast_succ,AddCircle.fourier_add,ih,AddCircle.fourier_one,pow_succ];rfl

theorem normalized_radial (R:ℝ) (hR:0<R) (ξ:Torus1):
    (↑R:ℂ)*circlePoint ξ/(↑R:ℂ)=circlePoint ξ:=
  mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')

/-- Every complex trigonometric polynomial has its real part represented
by the real part of an entire function on an actual radius-R circle. -/
theorem fourier_span_realpart_entire (R:ℝ) (hR:0<R)
    (g:C(Torus1,ℂ)) (hg:g∈Submodule.span ℂ (range (AddCircle.fourier (T:=1)))):
    ∀ c:ℂ,∃ P:ℂ→ℂ,Differentiable ℂ P ∧ ∀ ξ:Torus1,(P ((↑R:ℂ)*circlePoint ξ)).re=(c*g ξ).re :=by
  induction hg using Submodule.span_induction with
  | mem g hg=>
    obtain ⟨n,rfl⟩:=hg
    intro c
    obtain ⟨m,hm⟩:=Int.eq_nat_or_neg n
    rcases hm with hm|hm
    · refine ⟨fun w=>c*(w/(↑R:ℂ))^m,?_ ,?_⟩
      · exact (differentiable_id.div_const _).pow _ |>.const_mul _
      · intro ξ
        dsimp only
        rw [normalized_radial R hR,hm,fourier_nat_as_circlePoint_pow]
    · refine ⟨fun w=>(starRingEnd ℂ) c*(w/(↑R:ℂ))^m,?_ ,?_⟩
      · exact (differentiable_id.div_const _).pow _ |>.const_mul _
      · intro ξ
        dsimp only
        rw [normalized_radial R hR,hm,AddCircle.fourier_neg,fourier_nat_as_circlePoint_pow]
        rw [←Complex.conj_re (c*(starRingEnd ℂ) (circlePoint ξ^m)),map_mul,Complex.conj_conj]
  | zero=>
    intro c
    exact ⟨fun _=>0,differentiable_const _,fun ξ=>by simp⟩
  | add f g hf hg ihf ihg=>
    intro c
    obtain ⟨P,hP,hPe⟩:=ihf c
    obtain ⟨Q,hQ,hQe⟩:=ihg c
    refine ⟨fun w=>P w+Q w,hP.add hQ,?_⟩
    intro ξ
    simp only [Complex.add_re,hPe,hQe,ContinuousMap.add_apply,mul_add]
  | smul a g hg ih=>
    intro c
    obtain ⟨P,hP,hPe⟩:=ih (c*a)
    refine ⟨P,hP,?_⟩
    intro ξ
    rw [hPe]
    simp [smul_eq_mul,mul_assoc]

/-- Uniform approximation of any real continuous circular function by
real parts of entire functions, derived from Mathlib's Fourier/Stone-Weierstrass
theorem, with the real-part and negative-frequency step proved above. -/
theorem circle_realpart_approx (R:ℝ) (hR:0<R) (u:Torus1→ℝ) (hu:Continuous u) (ε:ℝ) (hε:0<ε):
    ∃ P:ℂ→ℂ,Differentiable ℂ P∧∀ ξ:Torus1,|(P ((↑R:ℂ)*circlePoint ξ)).re-u ξ|<ε :=by
  let g:C(Torus1,ℂ):=⟨fun ξ=>(↑(u ξ):ℂ),Complex.continuous_ofReal.comp hu⟩
  have hDense:Dense (↑(Submodule.span ℂ (range (AddCircle.fourier (T:=1)))):Set C(Torus1,ℂ)):=by
    rw [dense_iff_closure_eq]
    change ((Submodule.span ℂ (range (AddCircle.fourier (T:=1)))).topologicalClosure :Set C(Torus1,ℂ))=univ
    rw [AddCircle.span_fourier_closure_eq_top]
    rfl
  obtain ⟨h,hh,hgh⟩:=hDense.exists_dist_lt g hε
  obtain ⟨P,hP,hPe⟩:=fourier_span_realpart_entire R hR h hh 1
  refine ⟨P,hP,?_⟩
  intro ξ
  rw [hPe ξ,one_mul]
  have H:|(h ξ).re-u ξ|=|(h ξ-g ξ).re|:=by simp [g,Complex.sub_re]
  rw [H]
  calc
    _≤‖h ξ-g ξ‖:=Complex.abs_re_le_norm _
    _≤‖h-g‖:=ContinuousMap.norm_coe_le_norm (h-g) ξ
    _<ε:=by rw [←dist_eq_norm,dist_comm];exact hgh
end
end R466

end

/-! ## R466.ActualSubmean -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem radial_disk_continuous (f:ℂ→ℂ) (R:ℝ) (hR:0<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    Continuous (fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)):=
  hf.continuousOn.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])

/-- True log majorant with a positive regularizer, via actual outer approximants
and maximum modulus. No subharmonic or Poisson domination hypothesis. -/
theorem actual_poisson_log_majorant (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)) (δ:ℝ) (hδ:0<δ):
    ‖f w‖≤Real.exp (∫ ξ:Torus1,poissonKernel R w ξ*Real.log (‖f ((↑R:ℂ)*circlePoint ξ)‖+δ)):=by
  let F:=fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)
  let u:=fun ξ:Torus1=>Real.log (‖F ξ‖+δ)
  let K:=poissonKernel R w
  let A:=∫ ξ:Torus1,K ξ*u ξ
  have hF:Continuous F:=radial_disk_continuous f R hR hf
  have hu:Continuous u:=(hF.norm.add continuous_const).log (fun ξ=>ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ))
  have hK:Continuous K:=poissonKernel_continuous R hR w hw
  have hK0:∀ ξ,0≤K ξ:=poissonKernel_nonneg R hR w hw
  have hKI:Integrable K volume:=continuous_torus_integrable K hK
  have hKm:∫ ξ:Torus1,K ξ=1:=actual_poisson_mass R hR w hw
  have hApprox:∀ ε:ℝ,0<ε→‖f w‖≤Real.exp (A+2*ε):=by
    intro ε hε
    obtain ⟨P,hP,hPe⟩:=circle_realpart_approx R hR u hu ε hε
    let g:ℂ→ℂ:=fun z=>f z*Complex.exp (-P z)
    have hg:DifferentiableOn ℂ g (closedBall 0 R):=hf.mul ((hP.differentiableOn.neg).cexp)
    have hBoundary:∀ y∈sphere (0:ℂ) R,‖g y‖≤Real.exp ε:=by
      intro y hy
      obtain ⟨ξ,hξ⟩:=circle_angle_exists y
      have hy':‖y‖=R:=by simpa [mem_sphere,dist_zero_right] using hy
      rw [hy'] at hξ
      have H:=abs_lt.mp (hPe ξ)
      have Hexp:Real.exp (u ξ-(P ((↑R:ℂ)*circlePoint ξ)).re)≤Real.exp ε:=
        Real.exp_le_exp.mpr (by linarith [H.1])
      rw [Real.exp_sub,show Real.exp (u ξ)=‖F ξ‖+δ by unfold u;rw [Real.exp_log (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ)]] at Hexp
      have Hdiv:‖F ξ‖/Real.exp (P ((↑R:ℂ)*circlePoint ξ)).re≤Real.exp ε:=
        (div_le_div_of_nonneg_right (by linarith : ‖F ξ‖≤‖F ξ‖+δ) (Real.exp_pos _).le).trans Hexp
      unfold g
      rw [hξ,norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,←div_eq_mul_inv]
      exact Hdiv
    have hMax:‖g w‖≤Real.exp ε:=by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        ((hg.mono closure_ball_subset_closedBall).diffContOnCl)
      · rw [frontier_ball _ hR.ne']
        exact hBoundary
      · apply subset_closure
        simpa [mem_ball,dist_zero_right] using hw
    have hNorm:‖f w‖≤Real.exp (ε+(P w).re):=by
      unfold g at hMax
      rw [norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,←div_eq_mul_inv] at hMax
      exact (div_le_iff₀ (Real.exp_pos _)).mp hMax |>.trans_eq (Real.exp_add _ _).symm
    have hPint:(P w).re≤A+ε:=by
      rw [←actual_poisson_realpart P R hR w hw hP.differentiableOn]
      calc
        _≤∫ ξ:Torus1,K ξ*(u ξ+ε):=by
          apply integral_mono
          · exact continuous_torus_integrable _ (hK.mul (Complex.continuous_re.comp (hP.continuous.comp (continuous_const.mul circlePoint_continuous))))
          · exact continuous_torus_integrable _ (hK.mul (hu.add continuous_const))
          · intro ξ
            exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp (hPe ξ)).2]) (hK0 ξ)
        _=A+ε:=by
          simp only [mul_add]
          rw [integral_add (f:=fun ξ=>K ξ*u ξ) (g:=fun ξ=>K ξ*ε)
            (continuous_torus_integrable _ (hK.mul hu)) (hKI.mul_const ε),integral_mul_const,hKm,one_mul]
    exact hNorm.trans (Real.exp_le_exp.mpr (by linarith))
  have H: Tendsto (fun n:ℕ=>Real.exp (A+2*(1/((n:ℝ)+1)))) atTop (nhds (Real.exp A)):=by
    have H' := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)).const_add A
    simpa only [Function.comp_def, one_div, mul_zero, add_zero] using (Real.continuous_exp.continuousAt.tendsto.comp H')
  exact ge_of_tendsto H (Eventually.of_forall (fun n=>hApprox _ (one_div_pos.mpr (by positivity))))

/-- Jensen for exp in the actual Poisson probability weight; proof via tangent
inequality and actual integrals. -/
theorem poisson_exp_jensen (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (u:Torus1→ℝ) (hu:Continuous u) (s:ℝ):
    Real.exp (s*(∫ ξ:Torus1,poissonKernel R w ξ*u ξ))≤
      ∫ ξ:Torus1,poissonKernel R w ξ*Real.exp (s*u ξ):=by
  let K:=poissonKernel R w
  let A:=∫ ξ:Torus1,K ξ*u ξ
  have hK:Continuous K:=poissonKernel_continuous R hR w hw
  have hKI:Integrable K volume:=continuous_torus_integrable _ hK
  have hKm:∫ ξ:Torus1,K ξ=1:=actual_poisson_mass R hR w hw
  have hK0:∀ ξ,0≤K ξ:=poissonKernel_nonneg R hR w hw
  have hpoint:∀ ξ:Torus1,Real.exp (s*A)*(1+s*(u ξ-A))≤Real.exp (s*u ξ):=by
    intro ξ
    have H:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*(u ξ-A))) (Real.exp_pos (s*A)).le
    rw [←Real.exp_add,show s*A+s*(u ξ-A)=s*u ξ by ring,add_comm (s*(u ξ-A)) 1] at H
    exact H
  have hInt:Integrable (fun ξ:Torus1=>K ξ*(u ξ-A)) volume:=
    continuous_torus_integrable _ (hK.mul (hu.sub continuous_const))
  have Hzero:(∫ ξ:Torus1,K ξ*(u ξ-A))=0:=by
    simp only [mul_sub]
    rw [integral_sub (f:=fun ξ=>K ξ*u ξ) (g:=fun ξ=>K ξ*A)
      (continuous_torus_integrable _ (hK.mul hu)) (hKI.mul_const A),integral_mul_const,hKm,one_mul]
    exact sub_self A
  calc
    _=Real.exp (s*A)*(1+s*0):=by ring
    _=Real.exp (s*A)*(∫ ξ:Torus1,K ξ*(1+s*(u ξ-A))):=by
      rw [show (fun ξ:Torus1=>K ξ*(1+s*(u ξ-A)))=(fun ξ=>K ξ+s*(K ξ*(u ξ-A))) by funext ξ;ring,
        integral_add hKI (hInt.const_mul s),integral_const_mul,Hzero,hKm]
    _=(∫ ξ:Torus1,K ξ*(Real.exp (s*A)*(1+s*(u ξ-A)))):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      ring
    _≤_:=by
      apply integral_mono
      · exact continuous_torus_integrable _ (hK.mul (continuous_const.mul
          (continuous_const.add (continuous_const.mul (hu.sub continuous_const)))))
      · exact continuous_torus_integrable _ (hK.mul (Real.continuous_exp.comp (continuous_const.mul hu)))
      · intro ξ
        exact mul_le_mul_of_nonneg_left (hpoint ξ) (hK0 ξ)

/-- The genuine pointwise submean/Poisson-majorant inequality for every
positive analytic exponent, including 0<s<1. -/
theorem actual_analytic_poisson_power (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)) (s:ℝ) (hs:0<s):
    ‖f w‖^s≤∫ ξ:Torus1,poissonKernel R w ξ*‖f ((↑R:ℂ)*circlePoint ξ)‖^s:=by
  let F:=fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)
  let K:=poissonKernel R w
  have hF:Continuous F:=radial_disk_continuous f R hR hf
  have hK:Continuous K:=poissonKernel_continuous R hR w hw
  have hK0:∀ ξ,0≤K ξ:=poissonKernel_nonneg R hR w hw
  have H:∀ δ:ℝ,0<δ→‖f w‖^s≤∫ ξ:Torus1,K ξ*(‖F ξ‖+δ)^s:=by
    intro δ hδ
    let u:=fun ξ:Torus1=>Real.log (‖F ξ‖+δ)
    let A:=∫ ξ:Torus1,K ξ*u ξ
    have hu:Continuous u:=(hF.norm.add continuous_const).log (fun ξ=>ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ))
    calc
      _≤(Real.exp A)^s:=Real.rpow_le_rpow (norm_nonneg _) (actual_poisson_log_majorant f R hR w hw hf δ hδ) hs.le
      _=Real.exp (s*A):=by rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]
      _≤∫ ξ:Torus1,K ξ*Real.exp (s*u ξ):=poisson_exp_jensen R hR w hw u hu s
      _=_:=by
        apply integral_congr_ae
        filter_upwards with ξ
        unfold u
        rw [Real.rpow_def_of_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ),mul_comm (s:ℝ)]
  have hlim:Tendsto (fun n:ℕ=>∫ ξ:Torus1,K ξ*(‖F ξ‖+1/((n:ℝ)+1))^s) atTop
      (nhds (∫ ξ:Torus1,K ξ*‖F ξ‖^s)):=by
    apply tendsto_integral_of_dominated_convergence (fun ξ=>K ξ*(‖F ξ‖+1)^s)
    · intro n
      exact (hK.mul ((hF.norm.add continuous_const).rpow_const (fun _=>Or.inr hs.le))).aestronglyMeasurable
    · exact continuous_torus_integrable _ (hK.mul ((hF.norm.add continuous_const).rpow_const (fun _=>Or.inr hs.le)))
    · intro n
      exact ae_of_all _ (fun ξ=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hK0 ξ) (Real.rpow_nonneg (by positivity) _))]
        apply mul_le_mul_of_nonneg_left _ (hK0 ξ)
        apply Real.rpow_le_rpow (by positivity) _ hs.le
        have Hn:1/((n:ℝ)+1)≤1:=(div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n:0≤(n:ℝ))])
        linarith)
    · exact ae_of_all _ (fun ξ=>by
        have T: Tendsto (fun n:ℕ=>‖F ξ‖+1/((n:ℝ)+1)) atTop (nhds ‖F ξ‖):=by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add ‖F ξ‖
        exact (T.rpow_const (Or.inr hs.le)).const_mul _)
  exact ge_of_tendsto hlim (Eventually.of_forall (fun n=>H _ (one_div_pos.mpr (by positivity))))
end
end R466

end

/-! ## R466.ActualProductPoisson -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem continuous_torusProduct_integrable {d:ℕ} {E:Type*} [NormedAddCommGroup E]
    (f:(Fin d→Torus1)→E) (hf:Continuous f):Integrable f (torusMeasure d):=by
  rw [←integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

theorem continuous_torusProduct_memLp {d:ℕ} {E:Type*} [NormedAddCommGroup E]
    (f:(Fin d→Torus1)→E) (hf:Continuous f) (p:ℝ≥0∞):MemLp f p (torusMeasure d):=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_torusProduct_split {n:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f:(Fin (n+1)→Torus1)→E) (hf:Continuous f):
    (∫ x,f x ∂torusMeasure (n+1))=∫ a:Torus1,(∫ y:Fin n→Torus1,f (Fin.cons a y) ∂torusMeasure n):=by
  unfold torusMeasure
  have Hpres:=((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>(volume:Measure Torus1)) 0).symm)
  rw [←Hpres.integral_comp']
  have hi:Integrable (fun p:Torus1×(Fin n→Torus1)=>f (Fin.cons p.1 p.2)) (volume.prod (torusMeasure n)):=by
    rw [←integrableOn_univ]
    apply ContinuousOn.integrableOn_compact isCompact_univ
    apply Continuous.continuousOn
    exact hf.comp (continuous_pi (fun j=>by cases j using Fin.cases with
      | zero=>exact continuous_fst
      | succ j=>exact (continuous_apply j).comp continuous_snd))
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
  exact integral_prod _ hi

theorem actual_product_poisson_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:HardyRadius) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val) (s:ℝ) (hs:0<s):
    ‖f w‖^s≤∫ ξ:Fin d→Torus1,(∏ j,poissonKernel R.val (w j) (ξ j))*‖f (radialPoint R.val ξ)‖^s ∂torusMeasure d:=by
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f (radialPoint R.val ξ)=f w:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.real,Measure.pi_empty_univ]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℝ:=fun ξ=>(∏ j,poissonKernel R.val (w j) (ξ j))*‖f (radialPoint R.val ξ)‖^s
    have hG:Continuous G:=(continuous_finsetProd _ (fun j _=>(poissonKernel_continuous _ R.2.1 _ (hw j)).comp (continuous_apply j))).mul
      ((radialFunction_continuous f hf _ R.2.1.le R.2.2).norm.rpow_const (fun _=>Or.inr hs.le))
    have htail:Fin.tail w∈polydisc n 1:=fun j=>(hw j.succ).trans R.2.2
    have hHead:DifferentiableOn ℂ (fun a=>f (Fin.cons a (Fin.tail w))) (closedBall 0 R.val):=
      (analytic_slice_head f hf (Fin.tail w) htail).mono (fun a ha=>by
        change dist a 0<1
        exact lt_of_le_of_lt ha R.2.2)
    have Hhead:=actual_analytic_poisson_power (fun a=>f (Fin.cons a (Fin.tail w))) R.val R.2.1 (w 0) (hw 0) hHead s hs
    rw [Fin.cons_self_tail] at Hhead
    apply Hhead.trans
    change _≤∫ ξ,G ξ ∂torusMeasure (n+1)
    rw [integral_torusProduct_split G hG]
    have hEqual:∀ a:Torus1,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n)=
      poissonKernel R.val (w 0) a*
      (∫ y:Fin n→Torus1,(∏ j,poissonKernel R.val (w j.succ) (y j))*
        ‖f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (radialPoint R.val y))‖^s ∂torusMeasure n) :=by
      intro a
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold G
      rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
      simp only [Fin.cons_succ]
      congr 2
      apply congrArg (fun a=>‖f a‖^s)
      funext j
      cases j using Fin.cases <;> rfl
    simp only [hEqual]
    have hIntegrableRight:Integrable
        (fun a:Torus1=>∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n) volume:=by
      have H:Continuous (fun z:Torus1×(Fin n→Torus1)=>G (Fin.cons z.1 z.2)):=
        hG.comp (continuous_pi (fun j=>by cases j using Fin.cases with
          | zero=>exact continuous_fst
          | succ j=>exact (continuous_apply j).comp continuous_snd))
      have hi:Integrable (fun z:Torus1×(Fin n→Torus1)=>G (Fin.cons z.1 z.2)) (volume.prod (torusMeasure n)):=by
        rw [←integrableOn_univ]
        exact H.continuousOn.integrableOn_compact isCompact_univ
      exact hi.integral_prod_left
    apply integral_mono
    · exact continuous_torus_integrable _ ((poissonKernel_continuous _ R.2.1 _ (hw 0)).mul
        (((hf.1.comp_continuous (continuous_pi (fun j=>by cases j using Fin.cases with
          | zero=>exact continuous_const.mul circlePoint_continuous
          | succ j=>exact continuous_const))
          (fun ξ=>cons_mem_polydisc _ (by
            rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1]
            exact R.2.2) _ htail)).norm).rpow_const (fun _=>Or.inr hs.le)))
    · simpa only [hEqual] using hIntegrableRight
    · intro a
      apply mul_le_mul_of_nonneg_left _ (poissonKernel_nonneg _ R.2.1 _ (hw 0) a)
      have ha:‖(↑R.val:ℂ)*circlePoint a‖<1:=by
        rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1]
        exact R.2.2
      exact ih (fun y=>f (Fin.cons ((↑R.val:ℂ)*circlePoint a) y)) (analytic_slice_tail f hf _ ha)
        (Fin.tail w) (fun j=>hw j.succ)
end
end R466

end

/-! ## R466.ActualPoissonReceiver -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def circleOneMax (f:Torus1→ℝ≥0∞):Torus1→ℝ≥0∞:=
  countableBallMax volume denseBallCenter denseBallRadius f

theorem poisson_scaled_kernel_bound (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (θ ξ:Torus1)
    (hθ:w=(↑‖w‖:ℂ)*circlePoint θ):
    poissonKernel R w ξ≤8*(1-‖w‖/R)/(1-‖w‖/R+dist ξ θ)^2 :=by
  let v:ℂ:=w/(↑R:ℂ)
  have hnorm:‖v‖=‖w‖/R:=by unfold v;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hv:‖v‖<1:=by rw [hnorm];exact (div_lt_one hR).mpr hw
  have hvθ:v=(↑‖v‖:ℂ)*circlePoint θ:=by
    rw [hnorm,Complex.ofReal_div]
    unfold v
    rw [hθ]
    have hn:‖(↑‖w‖:ℂ)*circlePoint θ‖=‖w‖:=by
      rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w)]
    rw [hn,div_mul_eq_mul_div]
  have Hden: (1-‖v‖+dist ξ θ)/2≤‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖:=by
    have H:=hardy_denominator v hv θ ξ hvθ
    have He:‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖=‖1-(starRingEnd ℂ) v*circlePoint ξ‖:=by
      rw [←Complex.norm_conj (1-v*(starRingEnd ℂ) (circlePoint ξ)),map_sub,map_one,map_mul,Complex.conj_conj]
    rwa [He]
  rw [poissonKernel_formula R hR w hw ξ]
  change (1-(‖w‖/R)^2)/‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖^2≤_
  rw [hnorm] at Hden
  let h:=1-‖w‖/R
  have hh:0<h:=sub_pos.mpr ((div_lt_one hR).mpr hw)
  have hD:0<‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖:=by linarith [dist_nonneg (x:=ξ) (y:=θ)]
  have hsq:0<(h+dist ξ θ)^2:=by have H:0<h+dist ξ θ:=add_pos_of_pos_of_nonneg hh dist_nonneg;positivity
  have Hsq:((h+dist ξ θ)/2)^2≤‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖^2:=
    (sq_le_sq₀ (by unfold h;linarith [dist_nonneg (x:=ξ) (y:=θ)]) (norm_nonneg _)).mpr Hden
  have hnum:1-(‖w‖/R)^2≤2*h:=by unfold h;nlinarith
  calc
    _≤(2*h)/‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖^2:=div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _≤(2*h)/((h+dist ξ θ)/2)^2:=div_le_div_of_nonneg_left (by positivity) (by positivity) Hsq
    _=_:=by
      unfold h
      field_simp [show 1-‖w‖/R+dist ξ θ≠0 by change h+dist ξ θ≠0;exact ne_of_gt (add_pos_of_pos_of_nonneg hh dist_nonneg)]
      ring

/-- Actual one-axis Poisson average dominated at any receiver within M times
the true scaled height. All radii and angular locations are permitted. -/
theorem circle_poisson_receiver_bound (f:Torus1→ℝ≥0∞) (hf:Measurable f)
    (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (θ y:Torus1)
    (hθ:w=(↑‖w‖:ℂ)*circlePoint θ) (M:ℝ) (hM:1≤M)
    (hy:dist y θ≤M*(1-‖w‖/R)):
    (∫⁻ ξ,ENNReal.ofReal (poissonKernel R w ξ)*f ξ)≤ENNReal.ofReal (2048*M)*circleOneMax f y:=by
  let h:=1-‖w‖/R
  have hh:0<h:=sub_pos.mpr ((div_lt_one hR).mpr hw)
  have hMp:0<M:=lt_of_lt_of_le (by norm_num) hM
  let Q:ℕ→Set Torus1:=fun k=>closedBall θ (M*(2:ℝ)^k*h)
  let B:ℝ≥0∞:=ENNReal.ofReal (32/h)
  let ρ:ℝ≥0∞:=4⁻¹
  let V:ℝ≥0∞:=ENNReal.ofReal (2*M*h)
  let U:ℕ→Torus1→ℝ≥0∞:=fun k=>(Q k).indicator (fun _=>B*ρ^k)
  have hpoint:∀ ξ:Torus1,ENNReal.ofReal (poissonKernel R w ξ)≤∑' k,U k ξ:=by
    intro ξ
    have hex:∃ k:ℕ,dist ξ θ≤M*(2:ℝ)^k*h:=by
      obtain ⟨k,hk⟩:=((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (dist ξ θ/(M*h))).exists
      use k
      have H:dist ξ θ≤(2:ℝ)^k*(M*h):=(div_le_iff₀ (mul_pos hMp hh)).mp hk
      linarith
    let k:=Nat.find hex
    have hk:ξ∈Q k:=Nat.find_spec hex
    have Hk:ENNReal.ofReal (poissonKernel R w ξ)≤B*ρ^k:=by
      have H:=poisson_scaled_kernel_bound R hR w hw θ ξ hθ
      have hden:0<h+dist ξ θ:=add_pos_of_pos_of_nonneg hh dist_nonneg
      by_cases hk0:k=0
      · rw [hk0,pow_zero,mul_one]
        unfold B
        apply ENNReal.ofReal_le_ofReal
        calc
          _≤8*h/(h+dist ξ θ)^2:=H
          _≤8*h/h^2:=div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh)
            ((sq_le_sq₀ hh.le hden.le).mpr (by linarith [dist_nonneg (x:=ξ) (y:=θ)]))
          _≤32/h:=by
            rw [show 8*h/h^2=8/h by field_simp [hh.ne'] <;> ring]
            exact div_le_div_of_nonneg_right (by norm_num) hh.le
      · have hk':¬dist ξ θ≤M*(2:ℝ)^(k-1)*h:=Nat.find_min hex (by omega)
        have hklo:(2:ℝ)^(k-1)*h<dist ξ θ:=by
          have H':(2:ℝ)^(k-1)*h≤M*(2:ℝ)^(k-1)*h:=by
            have H':0≤(2:ℝ)^(k-1)*h:=by positivity
            linarith [mul_le_mul_of_nonneg_right hM H']
          exact H'.trans_lt (lt_of_not_ge hk')
        have hd':0<(2:ℝ)^(k-1)*h:=by positivity
        have Hsq:((2:ℝ)^(k-1)*h)^2≤(h+dist ξ θ)^2:=
          (sq_le_sq₀ hd'.le hden.le).mpr (by linarith)
        have hE:B*ρ^k=ENNReal.ofReal ((32/h)*((1/4:ℝ)^k)):=by
          unfold B ρ
          rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
          rw [show ENNReal.ofReal (1/4:ℝ)=(4:ℝ≥0∞)⁻¹ by rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)];norm_num]
        rw [hE]
        apply ENNReal.ofReal_le_ofReal
        calc
          _≤8*h/(h+dist ξ θ)^2:=H
          _≤8*h/((2:ℝ)^(k-1)*h)^2:=div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hd') Hsq
          _=(32/h)*((1/4:ℝ)^k):=by
            have hk1:k=(k-1)+1:=by omega
            conv_rhs=>rw [hk1,pow_succ]
            rw [mul_pow,←pow_mul, mul_comm (k-1),pow_mul]
            norm_num
            rw [one_div_pow]
            field_simp [hh.ne',show (4:ℝ)^(k-1)≠0 by positivity]
            ring
    have H:=ENNReal.le_tsum (f:=fun j=>U j ξ) k
    change U k ξ≤_ at H
    rw [show U k ξ=B*ρ^k from indicator_of_mem hk _] at H
    exact Hk.trans H
  have hQvol:∀ k,volume (Q k)≤V*(2:ℝ≥0∞)^k:=by
    intro k
    unfold Q V
    rw [circle_volume]
    apply (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq
    rw [show 2*(M*(2:ℝ)^k*h)=(2*M*h)*(2:ℝ)^k by ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hQy:∀ k,y∈Q k:=by
    intro k
    change dist y θ≤M*(2:ℝ)^k*h
    have H:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
    have HH:=mul_le_mul_of_nonneg_right H (mul_nonneg hMp.le hh.le)
    change dist y θ≤M*h at hy
    nlinarith
  have hQbound:∀ k,(∫⁻ ξ in Q k,f ξ)≤(16*(V*(2:ℝ≥0∞)^k))*circleOneMax f y:=by
    intro k
    have H:=arbitrary_ball_integral_bound volume 4 circle_volume_doubling circle_ball_pos circle_ball_finite
      f θ y (M*(2:ℝ)^k*h) (by positivity) (hQy k)
    have H':(∫⁻ ξ in Q k,f ξ)≤(16*volume (Q k))*circleOneMax f y:=by
      change _≤(16*volume (closedBall θ (M*(2:ℝ)^k*h)))*countableBallMax volume denseBallCenter denseBallRadius f y
      simpa [show (4:ℝ≥0∞)^2=16 by norm_num] using H
    exact H'.trans (mul_le_mul_left (mul_le_mul_right (hQvol k) _) _)
  calc
    _≤∫⁻ ξ,(∑' k,U k ξ)*f ξ:=lintegral_mono (fun ξ=>mul_le_mul_left (hpoint ξ) _)
    _=∑' k,∫⁻ ξ,U k ξ*f ξ:=by
      simp_rw [←ENNReal.tsum_mul_right]
      rw [lintegral_tsum (f:=fun k ξ=>U k ξ*f ξ) (fun k=>((measurable_const.indicator measurableSet_closedBall).mul hf).aemeasurable)]
    _≤∑' k,(B*ρ^k)*(16*(V*(2:ℝ≥0∞)^k))*circleOneMax f y:=by
      apply ENNReal.tsum_le_tsum
      intro k
      have hE:∀ ξ,U k ξ*f ξ=(Q k).indicator (fun ξ=>B*ρ^k*f ξ) ξ:=by
        intro ξ
        by_cases H:ξ∈Q k <;> simp [U,H]
      simp only [hE]
      rw [lintegral_indicator measurableSet_closedBall,lintegral_const_mul _ hf]
      exact (mul_le_mul_right (hQbound k) _).trans_eq (by ac_rfl)
    _=(B*16*V)*circleOneMax f y*∑' k,(ρ*2)^k:=by
      rw [←ENNReal.tsum_mul_left]
      congr 1
      funext k
      rw [mul_pow];ac_rfl
    _=_:=by
      have hρE:ρ=ENNReal.ofReal (1/4:ℝ):=by unfold ρ;rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)];norm_num
      have hρ2:ρ*2=ENNReal.ofReal (1/2:ℝ):=by
        rw [hρE,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
        norm_num
      have hgeo:(1-ENNReal.ofReal (1/2:ℝ))⁻¹=2:=by
        rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ (by norm_num),show (1:ℝ)-1/2=(2:ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [ENNReal.tsum_geometric,hρ2,hgeo]
      have hBV:B*V=ENNReal.ofReal (64*M):=by
        unfold B V
        rw [←ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hh.ne']
        ring
      rw [show B*16*V*circleOneMax f y*2=(B*V)*32*circleOneMax f y by rw [show (32:ℝ≥0∞)=2*16 by norm_num];ac_rfl,hBV,
        show (32:ℝ≥0∞)=ENNReal.ofReal 32 by norm_num,←ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
end
end R466

end

/-! ## R466.ActualProductPoissonReceiver -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000

/-- Actual product Poisson weighted integral controlled by iterated strong
maximal at every simultaneous nearby receiver. -/
theorem product_poisson_receiver (d:ℕ) (f:(Fin d→Torus1)→ℝ≥0∞) (hf:Measurable f)
    (R:ℝ) (hR:0<R) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R)
    (θ y:Fin d→Torus1) (hθ:∀ j,w j=(↑‖w j‖:ℂ)*circlePoint (θ j))
    (M:ℝ) (hM:1≤M) (hy:∀ j,dist (y j) (θ j)≤M*(1-‖w j‖/R)):
    (∫⁻ ξ:Fin d→Torus1,(∏ j,ENNReal.ofReal (poissonKernel R (w j) (ξ j)))*f ξ ∂torusMeasure d)≤
      (ENNReal.ofReal (2048*M))^d*circleStrongMax f y:=by
  let A:=ENNReal.ofReal (2048*M)
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f ξ=f y:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.pi_empty_univ,circleStrongMax,productBallMax]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℝ≥0∞:=fun ξ=>(∏ j,ENNReal.ofReal (poissonKernel R (w j) (ξ j)))*f ξ
    have hG:Measurable G:=(measurable_pi_prod
      (fun j ξ=>ENNReal.ofReal (poissonKernel R (w j) ξ))
      (fun j=>(poissonKernel_continuous _ hR _ (hw j)).measurable.ennreal_ofReal)).mul hf
    let g:Torus1→ℝ≥0∞:=fun t=>productBallMax volume denseBallCenter denseBallRadius n
      (fun x=>f (Fin.cons t x)) (Fin.tail y)
    have hg:Measurable g:=
      (productBallMax_measurable_param volume denseBallCenter denseBallRadius n Torus1
        (fun z=>f (Fin.cons z.1 z.2)) (hf.comp measurable_cons)).comp measurable_prodMk_right
    change (∫⁻ ξ,G ξ ∂torusMeasure (n+1))≤A^(n+1)*_
    unfold torusMeasure
    rw [lintegral_product_split (fun _=>volume) G hG]
    have Hpoint:∀ t:Torus1,
      (∫⁻ ξ:Fin n→Torus1,G (Fin.cons t ξ) ∂torusMeasure n)≤
      ENNReal.ofReal (poissonKernel R (w 0) t)*(A^n*g t):=by
      intro t
      have H:=ih (fun ξ=>f (Fin.cons t ξ)) (hf.comp (measurable_cons.comp (measurable_prodMk_left (x:=t))))
        (Fin.tail w) (fun j=>hw j.succ) (Fin.tail θ) (Fin.tail y) (fun j=>hθ j.succ) (fun j=>hy j.succ)
      have hmeas:Measurable (fun ξ:Fin n→Torus1=>(∏ j,ENNReal.ofReal (poissonKernel R (w j.succ) (ξ j)))*f (Fin.cons t ξ)):=
        (measurable_pi_prod (fun (j:Fin n) (ξ:Torus1)=>ENNReal.ofReal (poissonKernel R (w j.succ) ξ))
          (fun j:Fin n=>(poissonKernel_continuous R hR (w j.succ) (hw j.succ)).measurable.ennreal_ofReal)).mul
          (hf.comp (measurable_cons.comp (measurable_prodMk_left (x:=t))))
      unfold G
      simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]
      rw [lintegral_const_mul _ hmeas]
      exact mul_le_mul_right H _
    calc
      _≤∫⁻ t:Torus1,ENNReal.ofReal (poissonKernel R (w 0) t)*(A^n*g t):=lintegral_mono Hpoint
      _=A^n*(∫⁻ t:Torus1,ENNReal.ofReal (poissonKernel R (w 0) t)*g t):=by
        rw [←lintegral_const_mul (A^n) (f:=fun t=>ENNReal.ofReal (poissonKernel R (w 0) t)*g t)
          (((poissonKernel_continuous R hR _ (hw 0)).measurable.ennreal_ofReal).mul hg)]
        apply lintegral_congr
        intro t
        ac_rfl
      _≤A^n*(A*circleOneMax g (y 0)):=
        mul_le_mul_right (circle_poisson_receiver_bound g hg R hR _ (hw 0) _ _ (hθ 0) M hM (hy 0)) _
      _=_:=by rw [pow_succ,circleStrongMax,productBallMax];unfold circleOneMax g;ac_rfl
end
end R466

end
