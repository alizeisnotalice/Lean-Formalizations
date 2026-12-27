module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! ## R466.ActualWeakCover -/

@[expose] public section

/-! Genuine Vitali weak bound for finite families of metric closed balls
and a given doubling constant. Countable receipt follows by monotone
exhaustion and is not assumed as a maximal operator norm. -/
namespace R466
open Set MeasureTheory Metric
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem actual_finite_ball_weak_cover {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ:Measure X) (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (T:Finset ι) (c:ι→X) (r:ι→ℝ) (hr:∀ i∈T,0≤r i)
    (f:X→ℝ≥0∞) (l:ℝ≥0∞)
    (hAvg:∀ i∈T,l*μ (closedBall (c i) (r i))≤∫⁻ x in closedBall (c i) (r i), f x ∂μ) :
    l*μ (⋃ i∈T,closedBall (c i) (r i))≤C*∫⁻ x,f x ∂μ := by
  classical
  by_cases he:T.Nonempty
  · let R:=T.sup' he r
    have hrR:∀ i∈(T:Set ι),r i≤R:=fun i hi=>Finset.le_sup' r hi
    obtain ⟨S,hST,hdis,hcover⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (T:Set ι) c r R hrR 4 (by norm_num)
    have hSf:S.Finite:=T.finite_toSet.subset hST
    let U:=hSf.toFinset
    have hU:∀ i∈U,i∈T:=fun i hi=>hST (hSf.mem_toFinset.mp hi)
    have hdisU:(U:Set ι).PairwiseDisjoint (fun i=>closedBall (c i) (r i)):=by
      rw [show (U:Set ι)=S from hSf.coe_toFinset];exact hdis
    have hcov:(⋃ i∈T,closedBall (c i) (r i))⊆⋃ i∈U,closedBall (c i) (4*r i) := by
      rintro x hx
      obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp hx
      obtain ⟨j,hj,hs⟩:=hcover i hi
      exact mem_iUnion₂.mpr ⟨j,hSf.mem_toFinset.mpr hj,hs hx⟩
    have hsum : ∑ i∈U,l*μ (closedBall (c i) (r i))≤∫⁻ x,f x ∂μ := by
      calc
        _ ≤∑ i∈U,(∫⁻ x in closedBall (c i) (r i),f x ∂μ):=Finset.sum_le_sum (fun i hi=>hAvg i (hU i hi))
        _ =∫⁻ x in (⋃ i∈U,closedBall (c i) (r i)),f x ∂μ:=by rw [lintegral_biUnion_finset hdisU (fun _ _=>measurableSet_closedBall)]
        _ ≤ _:=lintegral_mono' Measure.restrict_le_self le_rfl
    calc
      _≤l*μ (⋃ i∈U,closedBall (c i) (4*r i)):=mul_le_mul_right (measure_mono hcov) l
      _≤l*∑ i∈U,μ (closedBall (c i) (4*r i)):=mul_le_mul_right (measure_biUnion_finset_le _ _) l
      _≤l*∑ i∈U,C*μ (closedBall (c i) (r i)):=mul_le_mul_right (Finset.sum_le_sum (fun i hi=>hC _ _ (hr i (hU i hi)))) l
      _=C*(∑ i∈U,l*μ (closedBall (c i) (r i))):=by simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ac_rfl
      _≤_:=mul_le_mul_right hsum C
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem actual_countable_ball_weak_cover {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ:Measure X) (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (c:ℕ→X) (r:ℕ→ℝ) (hr:∀ i,0≤r i)
    (f:X→ℝ≥0∞) (l:ℝ≥0∞)
    (hAvg:∀ i,l*μ (closedBall (c i) (r i))≤∫⁻ x in closedBall (c i) (r i), f x ∂μ) :
    l*μ (⋃ i,closedBall (c i) (r i))≤C*∫⁻ x,f x ∂μ := by
  rw [measure_iUnion_eq_iSup_accumulate,ENNReal.mul_iSup]
  apply iSup_le
  intro i
  have he: Set.accumulate (fun i=>closedBall (c i) (r i)) i =⋃ j∈Finset.range (i+1),closedBall (c j) (r j):=by
    ext x
    simp [Set.accumulate,Finset.mem_range,Nat.lt_succ_iff]
  rw [he]
  exact actual_finite_ball_weak_cover μ C hC _ c r (fun i _=>hr i) f l (fun i _=>hAvg i)

end
end R466

end

/-! ## R466.ActualBallMaximal -/

@[expose] public section

namespace R466
open Set MeasureTheory Metric Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

/-- Actual averages on a countable family of actual positive-radius balls.
The later geometry selects a dense set of centres and dyadic radii. -/
def ballAverage {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ:Measure X) (c:X) (r:ℝ) (f:X→ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x in closedBall c r,f x ∂μ)/μ (closedBall c r)

def countableBallMax {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ:Measure X) (c:ι→X) (r:ι→ℝ) (f:X→ℝ≥0∞) (x:X) : ℝ≥0∞ :=
  ⨆ i, (closedBall (c i) (r i)).indicator (fun _=>ballAverage μ (c i) (r i) f) x

theorem countableBallMax_measurable {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Countable ι] (μ:Measure X) (c:ι→X) (r:ι→ℝ) (f:X→ℝ≥0∞) :
    Measurable (countableBallMax μ c r f) := by
  unfold countableBallMax
  exact Measurable.iSup (fun i=>measurable_const.indicator measurableSet_closedBall)

theorem ballAverage_const_bound {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ:Measure X) (c:X) (r:ℝ) (f:X→ℝ≥0∞) (p:ℝ≥0∞)
    (hμ0:μ (closedBall c r)≠0) (hμt:μ (closedBall c r)≠∞) (hf:∀ x,f x≤p) :
    ballAverage μ c r f≤p := by
  unfold ballAverage
  apply (ENNReal.div_le_iff_le_mul (Or.inl hμ0) (Or.inl hμt)).mpr
  exact (lintegral_mono (f:=f) (g:=fun _=>p) hf).trans_eq (by rw [lintegral_const,Measure.restrict_apply_univ])

theorem countableBallMax_bound {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ:Measure X) (c:ι→X) (r:ι→ℝ)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    (f:X→ℝ≥0∞) (p:ℝ≥0∞) (hf:∀ x,f x≤p) :
    ∀ x,countableBallMax μ c r f x≤p := by
  intro x
  apply iSup_le
  intro i
  by_cases h:x∈closedBall (c i) (r i)
  · rw [indicator_of_mem h]
    exact ballAverage_const_bound μ _ _ f p (hμ0 i) (hμt i) hf
  · simp [indicator_of_notMem h]

theorem countableBallMax_weak {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Countable ι]
    (μ:Measure X) (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (c:ι→X) (r:ι→ℝ) (hr:∀ i,0≤r i)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    (f:X→ℝ≥0∞) (l:ℝ≥0∞) :
    l*μ {x|l<countableBallMax μ c r f x}≤C*∫⁻ x,f x ∂μ := by
  classical
  let J:={i:ι|l<ballAverage μ (c i) (r i) f}
  have he:{x|l<countableBallMax μ c r f x}=⋃ i:J,closedBall (c i.val) (r i.val):=by
    ext x
    change l<(⨆ i, (closedBall (c i) (r i)).indicator (fun _=>ballAverage μ (c i) (r i) f) x)↔_
    rw [lt_iSup_iff,mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      have hx:x∈closedBall (c i) (r i):=by
        by_contra hn
        rw [indicator_of_notMem hn] at hi
        exact (not_lt_of_ge zero_le) hi
      rw [indicator_of_mem hx] at hi
      exact ⟨⟨i,hi⟩,hx⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,by rw [indicator_of_mem hi];exact i.2⟩
  rw [he]
  by_cases hJn:Nonempty J
  · haveI:=hJn
    obtain ⟨e,he⟩:=exists_surjective_nat J
    have hU: (⋃ i:J,closedBall (c i.val) (r i.val))=⋃ j:ℕ,closedBall (c (e j).val) (r (e j).val):=by
      rw [←he.iUnion_comp]
    rw [hU]
    apply actual_countable_ball_weak_cover μ C hC _ _ (fun j=>hr (e j).val) f l
    intro j
    have H: l≤ballAverage μ (c (e j).val) (r (e j).val) f:=(e j).2.le
    exact mul_comm l _ ▸ (ENNReal.le_div_iff_mul_le (Or.inl (hμ0 _)) (Or.inl (hμt _))).mp H
  · haveI : IsEmpty J:=not_nonempty_iff.mp hJn
    simp

/-- The exact high/low truncation argument used for the strong norm. -/
theorem countableBallMax_truncated_level {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X]
    (μ:Measure X) (c:ι→X) (r:ι→ℝ)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    (f:X→ℝ≥0∞) (hf:Measurable f) (l:ℝ≥0∞) :
    {x|l+l<countableBallMax μ c r f x}⊆
      {x|l<countableBallMax μ c r ({x|l<f x}.indicator f) x} := by
  classical
  intro x hx
  change l+l<(⨆ i,(closedBall (c i) (r i)).indicator (fun _=>ballAverage μ (c i) (r i) f) x) at hx
  obtain ⟨i,hi⟩:=lt_iSup_iff.mp hx
  have hxB:x∈closedBall (c i) (r i):=by
    by_contra hn
    rw [indicator_of_notMem hn] at hi
    exact (not_lt_of_ge zero_le) hi
  rw [indicator_of_mem hxB] at hi
  let g:={x|l<f x}.indicator f
  let h:={x|f x≤l}.indicator f
  have hg:Measurable g:=hf.indicator (measurableSet_lt measurable_const hf)
  have hh:Measurable h:=hf.indicator (measurableSet_le hf measurable_const)
  have hfh: f=fun x=>g x+h x :=by
    funext x
    by_cases he:l<f x
    · have hn:¬f x≤l:=not_le.mpr he
      simp [g,h,he,hn]
    · simp [g,h,he,le_of_not_gt he]
  have hB:ballAverage μ (c i) (r i) f=ballAverage μ (c i) (r i) g+ballAverage μ (c i) (r i) h:=by
    unfold ballAverage
    conv_lhs=>rw [hfh,lintegral_add_left' hg.aemeasurable]
    rw [ENNReal.add_div]
  have hhB:ballAverage μ (c i) (r i) h≤l:=ballAverage_const_bound μ _ _ h l (hμ0 i) (hμt i) (fun x=>by
    by_cases he:f x≤l <;> simp [h,he])
  have hgl:l<ballAverage μ (c i) (r i) g:=by
    by_cases hn:l<ballAverage μ (c i) (r i) g
    · exact hn
    · exfalso
      have H:ballAverage μ (c i) (r i) f≤l+l:=by rw [hB];exact add_le_add (le_of_not_gt hn) hhB
      exact not_lt_of_ge H hi
  exact hgl.trans_le (le_iSup_of_le i (by rw [indicator_of_mem hxB]))

end
end R466

end

/-! ## R466.ActualStrongMaximal -/

@[expose] public section

namespace R466
open Set MeasureTheory Metric Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem positive_interval_power_lintegral {p R:ℝ} (hp:1<p) (hR:0≤R) :
    (∫⁻ t in Ioo 0 R, ENNReal.ofReal (t^(p-2)))=ENNReal.ofReal (R^(p-1)/(p-1)) := by
  have hpa:-1<p-2:=by linarith
  have hi:IntervalIntegrable (fun t:ℝ=>t^(p-2)) volume 0 R:=intervalIntegral.intervalIntegrable_rpow' hpa
  have hIoc:Integrable (fun t:ℝ=>t^(p-2)) (volume.restrict (Ioc 0 R)):=hi.1
  have hIoo:Integrable (fun t:ℝ=>t^(p-2)) (volume.restrict (Ioo 0 R)):=hIoc.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  rw [←ofReal_integral_eq_lintegral_ofReal hIoo (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht=>Real.rpow_nonneg ht.1.le _))]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hR,integral_rpow (Or.inl hpa)]
  rw [show p-2+1=p-1 by ring,Real.zero_rpow (by linarith : p-1≠0),sub_zero]

theorem actual_truncated_tail_power {X:Type*} [MeasurableSpace X] (μ:Measure X) [SFinite μ]
    (f:X→ℝ≥0∞) (hf:Measurable f) (hft:∀ x,f x≠∞) {p:ℝ} (hp:1<p) :
    ∫⁻ t in Ioi (0:ℝ),
      (∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)*ENNReal.ofReal (t^(p-2))
      =(∫⁻ x,(f x)^p ∂μ)/ENNReal.ofReal (p-1) := by
  let g:X×ℝ→ℝ≥0∞:=fun z=>if ENNReal.ofReal z.2<f z.1 then f z.1*ENNReal.ofReal (z.2^(p-2)) else 0
  have hg:Measurable g := Measurable.ite (measurableSet_lt (measurable_snd.ennreal_ofReal) (hf.comp measurable_fst))
    ((hf.comp measurable_fst).mul ((measurable_snd.pow_const _).ennreal_ofReal)) measurable_const
  have Houter:∀ t:ℝ,(∫⁻ x,g (x,t) ∂μ)=
      (∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)*ENNReal.ofReal (t^(p-2)) := by
    intro t
    rw [←lintegral_mul_const _ hf,←lintegral_indicator (measurableSet_lt measurable_const hf)]
    apply lintegral_congr
    intro x
    by_cases h:ENNReal.ofReal t<f x <;> simp [g,h]
  have Hinner:∀ x:X,(∫⁻ t in Ioi (0:ℝ),g (x,t))=
      f x*ENNReal.ofReal ((f x).toReal^(p-1)/(p-1)) := by
    intro x
    have hfx:ENNReal.ofReal (f x).toReal=f x:=ENNReal.ofReal_toReal (hft x)
    have H : (∫⁻ t in Ioi (0:ℝ),g (x,t))=∫⁻ t in Ioo 0 (f x).toReal, f x*ENNReal.ofReal (t^(p-2)) := by
      have hmeas:MeasurableSet {t:ℝ|ENNReal.ofReal t<f x}:=measurableSet_lt measurable_id.ennreal_ofReal measurable_const
      -- Indicator over the positive real line; endpoints are immaterial.
      change (∫⁻ t in Ioi (0:ℝ), {t:ℝ|ENNReal.ofReal t<f x}.indicator (fun t=>f x*ENNReal.ofReal (t^(p-2))) t) = _
      rw [lintegral_indicator hmeas,Measure.restrict_restrict hmeas]
      have hset: {t:ℝ|ENNReal.ofReal t<f x} ∩ Ioi (0:ℝ)=Ioo 0 (f x).toReal := by
        ext t
        constructor
        · rintro ⟨ht,ht'⟩
          have ht0:0<t:=ht'
          have ht1 : ENNReal.ofReal t<f x:=ht
          rw [←hfx,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le] at ht1
          exact ⟨ht0,ht1⟩
        · rintro ⟨ht,ht'⟩
          refine ⟨?_,ht⟩
          change ENNReal.ofReal t<f x
          rw [←hfx,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show 0≤t from ht.le)]
          exact ht'
      rw [hset]
    rw [H,lintegral_const_mul _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-2))) from (measurable_id.pow_const _).ennreal_ofReal),positive_interval_power_lintegral hp ENNReal.toReal_nonneg]
  calc
    _=(∫⁻ t in Ioi (0:ℝ),∫⁻ x,g (x,t) ∂μ):=by simp only [Houter]
    _=(∫⁻ x, (∫⁻ t in Ioi (0:ℝ),g (x,t)) ∂μ):=lintegral_lintegral_swap (f:=fun t x=>g (x,t)) (hg.comp measurable_swap).aemeasurable
    _=∫⁻ x,f x*ENNReal.ofReal ((f x).toReal^(p-1)/(p-1)) ∂μ:=by simp only [Hinner]
    _=∫⁻ x,(f x)^p/ENNReal.ofReal (p-1) ∂μ:=by
      apply lintegral_congr
      intro x
      have hfx:ENNReal.ofReal (f x).toReal=f x:=ENNReal.ofReal_toReal (hft x)
      calc
        f x * ENNReal.ofReal ((f x).toReal^(p-1)/(p-1))
            =ENNReal.ofReal ((f x).toReal*((f x).toReal^(p-1)/(p-1))) := by
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,hfx]
        _=ENNReal.ofReal ((f x).toReal^p/(p-1)):=by
          congr 1
          rw [←mul_div_assoc,mul_comm (f x).toReal ((f x).toReal^(p-1)),←Real.rpow_add_one' ENNReal.toReal_nonneg (by linarith : p-1+1≠0),show p-1+1=p by ring]
        _=_:=by rw [ENNReal.ofReal_div_of_pos (by linarith : 0<p-1),←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith : 0≤p),hfx]
    _=_:=by simp only [div_eq_mul_inv]; exact lintegral_mul_const _ (hf.pow_const p)

/-- Strong p bound for the actual countable-ball maximal operator of bounded inputs.
No maximal inequality is assumed. -/
theorem countableBallMax_strong_bounded {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Countable ι] (μ:Measure X) [SFinite μ] (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (c:ι→X) (r:ι→ℝ) (hr:∀ i,0≤r i)
    (hμ0:∀ i, μ (closedBall (c i) (r i))≠0) (hμt:∀ i, μ (closedBall (c i) (r i))≠∞)
    (f:X→ℝ≥0∞) (hf:Measurable f) (K:ℝ≥0∞) (hK:K≠∞) (hfK:∀ x,f x≤K)
    {p:ℝ} (hp:1<p) :
    (∫⁻ x,(countableBallMax μ c r f x)^p ∂μ) ≤
      ENNReal.ofReal (2^p)*(ENNReal.ofReal p*C)*
        ((∫⁻ x,(f x)^p ∂μ)/ENNReal.ofReal (p-1)) := by
  let m:=countableBallMax μ c r f
  have hm:Measurable m:=countableBallMax_measurable μ c r f
  have hmt:∀ x,m x≠∞:=fun x=>ne_top_of_le_ne_top hK (countableBallMax_bound μ c r hμ0 hμt f K hfK x)
  let g:X→ℝ:=fun x=>(m x).toReal/2
  have hg:Measurable g:=hm.ennreal_toReal.div_const _
  have hgn:∀ x,0≤g x:=fun x=>div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have H:∀ t:ℝ,0<t→μ {x|t<g x}*ENNReal.ofReal (t^(p-1))≤
      C*((∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)*ENNReal.ofReal (t^(p-2))) := by
    intro t ht
    let E:={x|ENNReal.ofReal t<f x}
    have hE:MeasurableSet E:=measurableSet_lt measurable_const hf
    have hsub:{x|t<g x}⊆{x|ENNReal.ofReal t<countableBallMax μ c r (E.indicator f) x}:=by
      apply Set.Subset.trans ?_ (countableBallMax_truncated_level μ c r hμ0 hμt f hf _)
      intro x hx
      change t<(m x).toReal/2 at hx
      change ENNReal.ofReal t+ENNReal.ofReal t<m x
      rw [←ENNReal.ofReal_add ht.le ht.le,←ENNReal.ofReal_toReal (hmt x),ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg ht.le ht.le)]
      linarith
    have H':ENNReal.ofReal t*μ {x|t<g x}≤C*∫⁻ x in E,f x ∂μ:=by
      rw [←lintegral_indicator hE]
      exact (mul_le_mul_right (measure_mono hsub) _).trans
        (countableBallMax_weak μ C hC c r hr hμ0 hμt (E.indicator f) _)
    have Hpow:ENNReal.ofReal t*ENNReal.ofReal (t^(p-2))=ENNReal.ofReal (t^(p-1)):=by
      rw [←ENNReal.ofReal_mul ht.le,mul_comm t _,←Real.rpow_add_one ht.ne',show p-2+1=p-1 by ring]
    calc
      _=(ENNReal.ofReal t*μ {x|t<g x})*ENNReal.ofReal (t^(p-2)):=by rw [mul_comm (ENNReal.ofReal t),mul_assoc,Hpow]
      _≤(C*(∫⁻ x in E,f x ∂μ))*ENNReal.ofReal (t^(p-2)):=mul_le_mul_left H' _
      _=_:=by rw [mul_assoc]
  have Hinteg:(∫⁻ t in Ioi (0:ℝ),μ {x|t<g x}*ENNReal.ofReal (t^(p-1))) ≤
      C*((∫⁻ x,(f x)^p ∂μ)/ENNReal.ofReal (p-1)) := by
    have hTail:Measurable (fun t:ℝ=>(∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)*ENNReal.ofReal (t^(p-2))):=by
      have hg':Measurable (fun z:ℝ×X=>if ENNReal.ofReal z.1<f z.2 then f z.2 else 0):=
        Measurable.ite (measurableSet_lt measurable_fst.ennreal_ofReal (hf.comp measurable_snd)) (hf.comp measurable_snd) measurable_const
      have hT:Measurable (fun t:ℝ=>(∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)):=by
        have he:∀ t:ℝ,(∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)=(∫⁻ x,if ENNReal.ofReal t<f x then f x else 0 ∂μ):=by
          intro t
          rw [←lintegral_indicator (measurableSet_lt measurable_const hf)]
          rfl
        simp only [he]
        exact hg'.lintegral_prod_right
      exact hT.mul ((measurable_id.pow_const _).ennreal_ofReal)
    rw [←actual_truncated_tail_power μ f hf (fun x=>ne_top_of_le_ne_top hK (hfK x)) hp,←lintegral_const_mul C hTail]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact H t ht
  have Hg:(∫⁻ x,ENNReal.ofReal (g x^p) ∂μ)≤ENNReal.ofReal p*C*
      ((∫⁻ x,(f x)^p ∂μ)/ENNReal.ofReal (p-1)) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hgn) hg.aemeasurable (by linarith : 0<p),mul_assoc]
    exact mul_le_mul_right Hinteg _
  have hidentity:∀ x,m x^p=ENNReal.ofReal (2^p)*ENNReal.ofReal (g x^p):=by
    intro x
    have h2:(2:ℝ)*g x=(m x).toReal:=by simp [g]; ring
    calc
      _=ENNReal.ofReal ((m x).toReal^p):=by rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith : 0≤p),ENNReal.ofReal_toReal (hmt x)]
      _=ENNReal.ofReal ((2*g x)^p):=by rw [h2]
      _=_:=by rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (hgn x),ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  change (∫⁻ x,m x^p ∂μ)≤_
  simp only [hidentity]
  rw [lintegral_const_mul _ (show Measurable (fun x=>ENNReal.ofReal (g x^p)) from (hg.pow_const _).ennreal_ofReal),mul_assoc]
  exact mul_le_mul_right Hg _
end
end R466

end

/-! ## R466.ActualGeometry -/

@[expose] public section
namespace R466
open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

abbrev Torus1:=AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)):=⟨by norm_num⟩
def circlePoint (x:Torus1):ℂ := x.toCircle
theorem circlePoint_norm (x:Torus1):‖circlePoint x‖=1:=Circle.norm_coe _
theorem circlePoint_add (x y:Torus1):circlePoint (x+y)=circlePoint x*circlePoint y := by
  unfold circlePoint
  rw [AddCircle.toCircle_add,Circle.coe_mul]

theorem circle_volume (x:Torus1) (r:ℝ):volume (closedBall x r)=ENNReal.ofReal (min 1 (2*r)) :=
  AddCircle.volume_closedBall 1 r

theorem circle_volume_doubling (x:Torus1) (r:ℝ) (hr:0≤r):
    volume (closedBall x (4*r)) ≤ 4*volume (closedBall x r) := by
  simp only [circle_volume]
  rw [show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h:2*r≤1
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (by ring_nf; rfl)
  · rw [min_eq_left (le_of_not_ge h)]; exact (min_le_left _ _).trans (by norm_num)

def areaMeasure : Measure ℂ := (ENNReal.ofReal (1/Real.pi)) • volume

theorem area_volume (x:ℂ) (r:ℝ) (hr:0≤r):areaMeasure (closedBall x r)=ENNReal.ofReal (r^2) := by
  rw [areaMeasure,Measure.smul_apply,Complex.volume_closedBall,smul_eq_mul]
  rw [show (2:ℕ)=(2:ℕ) from rfl, ←ENNReal.ofReal_pow hr]
  rw [show (↑NNReal.pi:ℝ≥0∞)=ENNReal.ofReal Real.pi by rw [ENNReal.coe_nnreal_eq];rfl]
  rw [mul_comm (ENNReal.ofReal (r^2)),←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  rw [one_div_mul_cancel (ne_of_gt Real.pi_pos),ENNReal.ofReal_one,one_mul]

theorem area_volume_doubling (x:ℂ) (r:ℝ) (hr:0≤r):
    areaMeasure (closedBall x (4*r))=16*areaMeasure (closedBall x r) := by
  rw [area_volume x _ (by positivity),area_volume x r hr,show (16:ℝ≥0∞)=ENNReal.ofReal 16 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- Unit-circle chord in the actual quotient metric, normalized circumference one. -/
theorem circle_chord_zero (x:Torus1):4*‖x‖≤‖1-circlePoint x‖ := by
  let e:=AddCircle.equivIco (1:ℝ) (-1/2)
  let t:ℝ:=(e x).val
  have ht:(t:Torus1)=x:=e.symm_apply_apply x
  have htI:(-1/2:ℝ)≤t ∧ t<1/2:=by
    have H: (e x).val∈Ico (-1/2:ℝ) ((-1/2:ℝ)+1):=(e x).2
    constructor
    · exact H.1
    · linarith [H.2]
  have habs:|t|≤1/2:=abs_le.mpr ⟨by linarith [htI.1],htI.2.le⟩
  have hnorm:‖x‖=|t|:=by
    rw [←ht,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa using habs)]
  have hexp:circlePoint x=Complex.exp ((↑(2*Real.pi*t):ℂ)*Complex.I):=by
    rw [←ht,circlePoint,AddCircle.toCircle_apply_mk,Circle.coe_exp]
    congr 2
    ring
  have hsq:‖1-circlePoint x‖^2=2-2*Real.cos (2*Real.pi*t):=by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,circlePoint_norm,
      one_mul,Complex.conj_re,hexp,Complex.exp_mul_I]
    rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,norm_one]
    ring
  have Hcos:Real.cos (2*Real.pi*t)≤1-2/Real.pi^2*(2*Real.pi*t)^2:=Real.cos_le_one_sub_mul_cos_sq (by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_left habs (show 0≤2*Real.pi by positivity)])
  have Hcos':Real.cos (2*Real.pi*t)≤1-8*t^2:=by
    calc
      _≤1-2/Real.pi^2*(2*Real.pi*t)^2:=Hcos
      _=_:=by field_simp [ne_of_gt Real.pi_pos];ring
  rw [hnorm]
  have Habs:|t|^2=t^2:=sq_abs t
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  nlinarith

theorem circle_chord (x y:Torus1):4*dist x y≤‖circlePoint x-circlePoint y‖ := by
  -- multiply by the unit circle point at y.
  have hp:circlePoint x=circlePoint y*circlePoint (x-y):=by
    rw [←circlePoint_add]
    congr 1
    abel
  calc
    _=4*‖x-y‖:=by rw [dist_eq_norm]
    _≤‖1-circlePoint (x-y)‖:=circle_chord_zero _
    _=_:=by
      rw [hp,show circlePoint y*circlePoint (x-y)-circlePoint y=circlePoint y*(circlePoint (x-y)-1) by ring,norm_mul,circlePoint_norm,one_mul,norm_sub_rev]

theorem circle_angle_exists (z:ℂ):∃ θ:Torus1,z=(↑‖z‖:ℂ)*circlePoint θ := by
  by_cases hz:z=0
  · use 0
    simp [hz]
  · let w:Circle:=⟨z/(↑‖z‖:ℂ),by
      change z/(↑‖z‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)⟩
    let e:=AddCircle.homeomorphCircle (T:=(1:ℝ)) (by norm_num)
    use e.symm w
    have h: circlePoint (e.symm w)= (w:ℂ):=by
      unfold circlePoint
      rw [←AddCircle.homeomorphCircle_apply (by norm_num : (1:ℝ)≠0)]
      exact congrArg Subtype.val (e.apply_symm_apply w)
    rw [h]
    change z=↑‖z‖*(z/↑‖z‖)
    have hzn:(↑‖z‖:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hzn]

/-- Szegő denominator lower bound on the actual boundary. -/
theorem hardy_denominator (z:ℂ) (hz:‖z‖<1) (θ ξ:Torus1) (hθ:z=(↑‖z‖:ℂ)*circlePoint θ):
    (1-‖z‖+dist ξ θ)/2≤‖1-(starRingEnd ℂ) z*circlePoint ξ‖ := by
  let u:=circlePoint θ
  let v:=circlePoint ξ
  have hu:‖u‖=1:=circlePoint_norm _
  have hv:‖v‖=1:=circlePoint_norm _
  have hs:‖(starRingEnd ℂ) z*v‖=‖z‖:=by rw [norm_mul,Complex.norm_conj,hv,mul_one]
  have hh:1-‖z‖≤‖1-(starRingEnd ℂ) z*v‖:=by
    have H:=norm_le_insert' (1:ℂ) ((starRingEnd ℂ) z*v)
    rw [norm_one,hs] at H
    linarith
  have hc:‖1-(starRingEnd ℂ) z*v‖=‖u-(↑‖z‖:ℂ)*v‖:=by
    have H: u*(1-(starRingEnd ℂ) z*v)=u-(↑‖z‖:ℂ)*v:=by
      have hc':u*(starRingEnd ℂ) u=1:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu];norm_num
      calc
        _=u*(1-(starRingEnd ℂ) ((↑‖z‖:ℂ)*u)*v):=by rw [←hθ]
        _=u-(↑‖z‖:ℂ)*(u*(starRingEnd ℂ) u)*v:=by simp;ring
        _=_:=by rw [hc',mul_one]
    rw [←H,norm_mul,hu,one_mul]
  have hdiff:‖v-(↑‖z‖:ℂ)*v‖=1-‖z‖:=by
    rw [show v-(↑‖z‖:ℂ)*v=((1:ℂ)-↑‖z‖)*v by ring,norm_mul,hv,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have htri:‖v-u‖≤1-‖z‖+‖1-(starRingEnd ℂ) z*v‖:=by
    calc
      _≤‖v-(↑‖z‖:ℂ)*v‖+‖(↑‖z‖:ℂ)*v-u‖:=by simpa only [dist_eq_norm] using dist_triangle v ((↑‖z‖:ℂ)*v) u 
      _=_:=by rw [hdiff,norm_sub_rev _ u,←hc]
  have H:=circle_chord ξ θ
  change 4*dist ξ θ≤‖v-u‖ at H
  change _≤‖1-(starRingEnd ℂ) z*v‖
  linarith

/-- Exact disk identity and lower bound for the Bergman denominator. -/
theorem bergman_denominator_square (z w:ℂ):
    ‖1-(starRingEnd ℂ) z*w‖^2=‖w-z‖^2+(1-‖z‖^2)*(1-‖w‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem bergman_denominator (z w:ℂ) (hz:‖z‖<1) (hw:‖w‖<1):
    (1-‖z‖+dist w z)/2 ≤ ‖1-(starRingEnd ℂ) z*w‖ := by
  let D:=‖1-(starRingEnd ℂ) z*w‖
  have hh:1-‖z‖≤D:=by
    have H:=norm_le_insert' (1:ℂ) ((starRingEnd ℂ) z*w)
    rw [norm_one,norm_mul,Complex.norm_conj] at H
    change 1-‖z‖≤D
    nlinarith [mul_le_mul_of_nonneg_left hw.le (norm_nonneg z)]
  have hd:dist w z≤D:=by
    rw [dist_eq_norm]
    have H:=bergman_denominator_square z w
    have Hpos:0≤(1-‖z‖^2)*(1-‖w‖^2):=mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
    by_contra hh'
    have hlt:D<‖w-z‖:=lt_of_not_ge hh'
    have Hlt:=sq_lt_sq' (show -‖w-z‖<D by linarith [norm_nonneg (w-z),norm_nonneg (1-(starRingEnd ℂ) z*w)]) hlt
    change D^2=_ at H
    linarith
  change _≤D
  linarith
end
end R466

end

/-! ## R466.ActualKernelTails -/

@[expose] public section
namespace R466
open Set Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

/-- Genuine dyadic tails over balls; no integer radius discretization of the input. -/
theorem dyadic_kernel_tail {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ:Measure X) (c:X) (h:ℝ) (hh:0<h) (u:X→ℝ≥0∞) (H D B ρ:ℝ≥0∞)
    (hvol:∀ k:ℕ,μ (closedBall c ((2:ℝ)^k*h))≤H*D^k)
    (hdec:∀ k:ℕ,∀ x, (2:ℝ)^k*h<dist x c→u x≤B*ρ^k)
    (N:ℕ):
    (∫⁻ x in (closedBall c ((2:ℝ)^N*h))ᶜ,u x ∂μ) ≤
      B*H*D*(D*ρ)^N*(1-D*ρ)⁻¹ := by
  let F:ℕ→X→ℝ≥0∞:=fun k=>(closedBall c ((2:ℝ)^(N+k+1)*h)).indicator (fun _=>B*ρ^(N+k))
  have hF:∀ k,Measurable (F k):=fun k=>measurable_const.indicator measurableSet_closedBall
  have hpoint:∀ x∈(closedBall c ((2:ℝ)^N*h))ᶜ,u x≤∑' k,F k x := by
    intro x hx
    have hx0: (2:ℝ)^N*h<dist x c:=lt_of_not_ge hx
    have hex:∃ k:ℕ,dist x c≤(2:ℝ)^(N+k+1)*h:=by
      obtain ⟨k,hk⟩:=((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (dist x c/h)).exists
      have hk':dist x c≤(2:ℝ)^k*h:=(div_le_iff₀ hh).mp hk
      exact ⟨k,hk'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hh.le)⟩
    let k:=Nat.find hex
    have hk: x∈closedBall c ((2:ℝ)^(N+k+1)*h):=Nat.find_spec hex
    have hklo:(2:ℝ)^(N+k)*h<dist x c:=by
      by_cases hz:k=0
      · simpa [hz] using hx0
      · have H:¬dist x c≤(2:ℝ)^(N+(k-1)+1)*h:=Nat.find_min hex (by omega)
        have he:N+(k-1)+1=N+k:=by omega
        rw [he] at H
        exact lt_of_not_ge H
    have H:=ENNReal.le_tsum (f:=fun j=>F j x) k
    rw [show F k x=B*ρ^(N+k) from indicator_of_mem hk _] at H
    exact (hdec (N+k) x hklo).trans H
  calc
    _≤∫⁻ x in (closedBall c ((2:ℝ)^N*h))ᶜ,∑' k,F k x ∂μ:=lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_closedBall.compl hpoint)
    _≤∫⁻ x,∑' k,F k x ∂μ:=lintegral_mono' Measure.restrict_le_self le_rfl
    _=∑' k,∫⁻ x,F k x ∂μ:=lintegral_tsum (fun k=>(hF k).aemeasurable)
    _≤∑' k,B*H*D*(D*ρ)^N*(D*ρ)^k:=by
      apply ENNReal.tsum_le_tsum
      intro k
      unfold F
      rw [lintegral_indicator measurableSet_closedBall,lintegral_const,Measure.restrict_apply_univ]
      calc
        _≤B*ρ^(N+k)*(H*D^(N+k+1)):=mul_le_mul_right (hvol _) _
        _=_:=by simp only [pow_add,pow_one,mul_pow]; ac_rfl
    _=_:=by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

/-- Actual full integral bound using the cap on the central ball. -/
theorem dyadic_kernel_integral {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ:Measure X) (c:X) (h:ℝ) (hh:0<h) (u:X→ℝ≥0∞) (H D B ρ:ℝ≥0∞)
    (hvol:∀ k:ℕ,μ (closedBall c ((2:ℝ)^k*h))≤H*D^k)
    (hdec:∀ k:ℕ,∀ x, (2:ℝ)^k*h<dist x c→u x≤B*ρ^k)
    (hcap:∀ x,u x≤B):
    (∫⁻ x,u x ∂μ)≤B*H+B*H*D*(1-D*ρ)⁻¹ := by
  rw [←lintegral_add_compl _ measurableSet_closedBall]
  apply add_le_add
  · calc
      _≤∫⁻ x in closedBall c h,(B:ℝ≥0∞) ∂μ:=lintegral_mono hcap
      _=B*μ (closedBall c h):=by simp
      _≤B*H:=mul_le_mul_right (by simpa using hvol 0) _
  · simpa using dyadic_kernel_tail μ c h hh u H D B ρ hvol hdec 0
end
end R466

end

/-! ## R466.ActualOneKernel -/

@[expose] public section
namespace R466
open Set Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def diskRatio (z w:ℂ):ℝ:=‖(↑((1-‖z‖^2):ℝ):ℂ)/(1-(starRingEnd ℂ) z*w)‖
def hardyKernelAmplitude (q:ℝ) (z:ℂ) (ξ:Torus1):ℝ≥0∞:=(ENNReal.ofReal (diskRatio z (circlePoint ξ)))^q
def bergmanKernelAmplitude (q:ℝ) (z:ℂ) (w:ℂ):ℝ≥0∞:=
  (ball (0:ℂ) 1).indicator (fun w=>(ENNReal.ofReal (diskRatio z w))^(2*q)) w

theorem diskRatio_bound (z w:ℂ) (hz:‖z‖<1) {t:ℝ} (ht:0≤t)
    (hd:(1-‖z‖+t)/2≤‖1-(starRingEnd ℂ) z*w‖):
    diskRatio z w≤4*((1-‖z‖)/(1-‖z‖+t)) := by
  have hp:0<1-‖z‖+t:=by linarith
  have hdpos:0<‖1-(starRingEnd ℂ) z*w‖:=by linarith
  have hnum:0≤1-‖z‖^2:=by nlinarith [norm_nonneg z]
  unfold diskRatio
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnum]
  apply (div_le_iff₀ hdpos).mpr
  have H1:0≤4*((1-‖z‖)/(1-‖z‖+t)):=mul_nonneg (by norm_num) (div_nonneg (by linarith) hp.le)
  calc
    _≤2*(1-‖z‖):=by nlinarith [sq_nonneg (1-‖z‖)]
    _=4*((1-‖z‖)/(1-‖z‖+t))*((1-‖z‖+t)/2):=by field_simp;ring
    _≤_:=mul_le_mul_of_nonneg_left hd H1

theorem diskRatio_global_bound (z w:ℂ) (hz:‖z‖<1) {t:ℝ} (ht:0≤t)
    (hd:(1-‖z‖+t)/2≤‖1-(starRingEnd ℂ) z*w‖):diskRatio z w≤4:=by
  have hp:0<1-‖z‖+t:=by linarith
  have H:(1-‖z‖)/(1-‖z‖+t)≤1:=(div_le_iff₀ hp).mpr (by linarith)
  exact (diskRatio_bound z w hz ht hd).trans (by linarith)

theorem diskRatio_dyadic_bound (z w:ℂ) (hz:‖z‖<1) {t:ℝ} (ht:0≤t)
    (hd:(1-‖z‖+t)/2≤‖1-(starRingEnd ℂ) z*w‖)
    (k:ℕ) (hk:(2:ℝ)^k*(1-‖z‖)<t):diskRatio z w≤4/(2:ℝ)^k := by
  have hp:0<1-‖z‖+t:=by linarith
  have H:(1-‖z‖)/(1-‖z‖+t)≤1/(2:ℝ)^k:=
    (div_le_div_iff₀ hp (by positivity)).mpr (by linarith)
  exact (diskRatio_bound z w hz ht hd).trans (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left H (show (0:ℝ)≤4 by norm_num))

theorem dyadic_power_ident (p:ℝ) (hp:0≤p) (k:ℕ):
    (ENNReal.ofReal (4/(2:ℝ)^k))^p=(ENNReal.ofReal 4)^p*((2:ℝ≥0∞)^(-p))^k := by
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.div_rpow_of_nonneg _ _ hp,ENNReal.rpow_neg,div_eq_mul_inv]
  congr 1
  have he:ENNReal.ofReal 2=(2:ℝ≥0∞):=by norm_num
  rw [he,show ((2:ℝ≥0∞)^k)^p=((2:ℝ≥0∞)^p)^k by
    rw [←ENNReal.rpow_natCast _ k,←ENNReal.rpow_mul,mul_comm (↑k:ℝ),ENNReal.rpow_mul,ENNReal.rpow_natCast],←ENNReal.inv_pow]

theorem hardyAmplitude_cap (q:ℝ) (hq:0≤q) (z:ℂ) (hz:‖z‖<1) (ξ:Torus1):
    hardyKernelAmplitude q z ξ≤(ENNReal.ofReal 4)^q := by
  obtain ⟨θ,hθ⟩:=circle_angle_exists z
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (diskRatio_global_bound z _ hz dist_nonneg (hardy_denominator z hz θ ξ hθ))) hq

theorem hardyAmplitude_tail (q:ℝ) (hq:0≤q) (z:ℂ) (hz:‖z‖<1) (θ:Torus1)
    (hθ:z=(↑‖z‖:ℂ)*circlePoint θ) (k:ℕ) (ξ:Torus1)
    (hk:(2:ℝ)^k*(1-‖z‖)<dist ξ θ):
    hardyKernelAmplitude q z ξ≤(ENNReal.ofReal 4)^q*((2:ℝ≥0∞)^(-q))^k := by
  rw [←dyadic_power_ident q hq k]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (diskRatio_dyadic_bound z _ hz dist_nonneg (hardy_denominator z hz θ ξ hθ) k hk)) hq

theorem bergmanAmplitude_cap (q:ℝ) (hq:0≤q) (z:ℂ) (hz:‖z‖<1) (w:ℂ):
    bergmanKernelAmplitude q z w≤(ENNReal.ofReal 4)^(2*q) := by
  by_cases hw:w∈ball (0:ℂ) 1
  · rw [bergmanKernelAmplitude,indicator_of_mem hw]
    have hw':‖w‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (diskRatio_global_bound z w hz dist_nonneg (bergman_denominator z w hz hw'))) (by linarith)
  · simp [bergmanKernelAmplitude,indicator_of_notMem hw]

theorem bergmanAmplitude_tail (q:ℝ) (hq:0≤q) (z:ℂ) (hz:‖z‖<1) (k:ℕ) (w:ℂ)
    (hk:(2:ℝ)^k*(1-‖z‖)<dist w z):
    bergmanKernelAmplitude q z w≤(ENNReal.ofReal 4)^(2*q)*((2:ℝ≥0∞)^(-(2*q)))^k := by
  rw [←dyadic_power_ident (2*q) (by linarith) k]
  by_cases hw:w∈ball (0:ℂ) 1
  · rw [bergmanKernelAmplitude,indicator_of_mem hw]
    have hw':‖w‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (diskRatio_dyadic_bound z w hz dist_nonneg (bergman_denominator z w hz hw') k hk)) (by linarith)
  · simp [bergmanKernelAmplitude,indicator_of_notMem hw]

theorem circle_dyadic_volume (θ:Torus1) (h:ℝ) (hh:0<h) (k:ℕ):
    volume (closedBall θ ((2:ℝ)^k*h))≤ENNReal.ofReal (2*h)*(2:ℝ≥0∞)^k := by
  rw [circle_volume]
  apply (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq
  rw [show 2*((2:ℝ)^k*h)=(2*h)*(2:ℝ)^k by ring,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem area_dyadic_volume (z:ℂ) (h:ℝ) (hh:0<h) (k:ℕ):
    areaMeasure (closedBall z ((2:ℝ)^k*h))≤ENNReal.ofReal (h^2)*(4:ℝ≥0∞)^k := by
  rw [area_volume z _ (by positivity)]
  rw [show ((2:ℝ)^k*h)^2=h^2*(4:ℝ)^k by rw [mul_pow,←pow_mul,mul_comm k, pow_mul];norm_num;ring,
    ENNReal.ofReal_mul (sq_nonneg h),ENNReal.ofReal_pow (p:=4) (by norm_num)]
  norm_num

theorem hardy_one_kernel_integral (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (θ:Torus1)
    (hθ:z=(↑‖z‖:ℂ)*circlePoint θ):
    (∫⁻ ξ,hardyKernelAmplitude q z ξ)≤
      (ENNReal.ofReal 4)^q*ENNReal.ofReal (2*(1-‖z‖))+
      (ENNReal.ofReal 4)^q*ENNReal.ofReal (2*(1-‖z‖))*2*(1-2*(2:ℝ≥0∞)^(-q))⁻¹ :=
  dyadic_kernel_integral volume θ (1-‖z‖) (by linarith) _ _ 2 _ _
    (circle_dyadic_volume θ _ (by linarith))
    (hardyAmplitude_tail q (by linarith) z hz θ hθ)
    (hardyAmplitude_cap q (by linarith) z hz)

theorem hardy_one_kernel_tail (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (θ:Torus1)
    (hθ:z=(↑‖z‖:ℂ)*circlePoint θ) (N:ℕ):
    (∫⁻ ξ in (closedBall θ ((2:ℝ)^N*(1-‖z‖)))ᶜ,hardyKernelAmplitude q z ξ)≤
      (ENNReal.ofReal 4)^q*ENNReal.ofReal (2*(1-‖z‖))*2*(2*(2:ℝ≥0∞)^(-q))^N*(1-2*(2:ℝ≥0∞)^(-q))⁻¹ :=
  dyadic_kernel_tail volume θ (1-‖z‖) (by linarith) _ _ 2 _ _
    (circle_dyadic_volume θ _ (by linarith))
    (hardyAmplitude_tail q (by linarith) z hz θ hθ) N

theorem bergman_one_kernel_integral (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1):
    (∫⁻ w,bergmanKernelAmplitude q z w ∂areaMeasure)≤
      (ENNReal.ofReal 4)^(2*q)*ENNReal.ofReal ((1-‖z‖)^2)+
      (ENNReal.ofReal 4)^(2*q)*ENNReal.ofReal ((1-‖z‖)^2)*4*(1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹ :=
  dyadic_kernel_integral areaMeasure z (1-‖z‖) (by linarith) _ _ 4 _ _
    (area_dyadic_volume z _ (by linarith))
    (bergmanAmplitude_tail q (by linarith) z hz)
    (bergmanAmplitude_cap q (by linarith) z hz)

theorem bergman_one_kernel_tail (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (N:ℕ):
    (∫⁻ w in (closedBall z ((2:ℝ)^N*(1-‖z‖)))ᶜ,bergmanKernelAmplitude q z w ∂areaMeasure)≤
      (ENNReal.ofReal 4)^(2*q)*ENNReal.ofReal ((1-‖z‖)^2)*4*(4*(2:ℝ≥0∞)^(-(2*q)))^N*(1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹ :=
  dyadic_kernel_tail areaMeasure z (1-‖z‖) (by linarith) _ _ 4 _ _
    (area_dyadic_volume z _ (by linarith))
    (bergmanAmplitude_tail q (by linarith) z hz) N
end
end R466

end

/-! ## R466.ActualProduct -/

@[expose] public section
namespace R466
open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem measurable_pi_prod {ι X:Type*} [Fintype ι] [MeasurableSpace X]
    (u:ι→X→ℝ≥0∞) (hu:∀ i,Measurable (u i)):
    Measurable (fun x:ι→X=>∏ i,u i (x i)) :=
  Finset.measurable_prod _ (fun i _=>(hu i).comp (measurable_pi_apply i))

theorem lintegral_fin_prod {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]
    {d:ℕ} (u:Fin d→X→ℝ≥0∞) (hu:∀ i,Measurable (u i)):
    (∫⁻ x:Fin d→X,∏ i,u i (x i) ∂Measure.pi (fun _=>μ))=∏ i,∫⁻ t,u i t ∂μ := by
  induction d with
  | zero => simp [Measure.pi_empty_univ]
  | succ n ih =>
    calc
      _=(∫⁻ x:X×(Fin n→X),u 0 x.1*(∏ i:Fin n,u i.succ (x.2 i)) ∂μ.prod (Measure.pi (fun _=>μ))) := by
        let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>X) 0
        have H:=((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) 0).symm).lintegral_comp_emb
          e.symm.measurableEmbedding (fun x:Fin (n+1)→X=>∏ i,u i (x i))
        rw [←H]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
          Fin.zero_succAbove,cast_eq,Fin.cons_zero]
      _=(∫⁻ t,u 0 t ∂μ)*(∫⁻ x:Fin n→X,∏ i,u i.succ (x i) ∂Measure.pi (fun _=>μ)) :=
        lintegral_prod_mul (hu _).aemeasurable (measurable_pi_prod _ (fun i:Fin n=>hu i.succ)).aemeasurable
      _=_:=by rw [ih _ (fun i=>hu i.succ),Fin.prod_univ_succ]

theorem product_integral_bound {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]
    {d:ℕ} (u:Fin d→X→ℝ≥0∞) (hu:∀ i,Measurable (u i)) (a:Fin d→ℝ≥0∞) (C:ℝ≥0∞)
    (hMass:∀ i,(∫⁻ x,u i x ∂μ)≤C*a i):
    (∫⁻ x:Fin d→X,∏ i,u i (x i) ∂Measure.pi (fun _=>μ))≤C^d*(∏ i,a i) := by
  rw [lintegral_fin_prod μ u hu]
  calc
    _≤∏ i,C*a i:=Finset.prod_le_prod' (fun i _=>hMass i)
    _=_:=by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Genuine product kernel complement tail, by coordinate union and Tonelli. -/
theorem product_integral_tail {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]
    {d:ℕ} (u:Fin d→X→ℝ≥0∞) (hu:∀ i,Measurable (u i)) (R:Fin d→Set X)
    (hR:∀ i,MeasurableSet (R i)) (a:Fin d→ℝ≥0∞) (C δ:ℝ≥0∞)
    (hMass:∀ i,(∫⁻ x,u i x ∂μ)≤C*a i)
    (hTail:∀ i,(∫⁻ x in (R i)ᶜ,u i x ∂μ)≤δ*a i):
    (∫⁻ x:Fin d→X in (univ.pi R)ᶜ,∏ i,u i (x i) ∂Measure.pi (fun _=>μ))≤
      (d:ℝ≥0∞)*δ*C^(d-1)*(∏ i,a i) := by
  classical
  let v:Fin d→Fin d→X→ℝ≥0∞:=fun j i=>if i=j then (R i)ᶜ.indicator (u i) else u i
  have hv:∀ j i,Measurable (v j i):=by
    intro j i
    by_cases h:i=j
    · subst i
      simp only [v,if_true]
      exact (hu j).indicator (hR j).compl
    · simp [v,h,hu]
  let muPi:=Measure.pi (fun _:Fin d=>μ)
  have hpoint:∀ x:Fin d→X,((univ.pi R)ᶜ.indicator (fun x=>∏ i,u i (x i))) x≤
      ∑ j,∏ i,v j i (x i) := by
    intro x
    by_cases hx:x∈univ.pi R
    · rw [indicator_of_notMem (show x ∉ (univ.pi R)ᶜ from fun h => h hx)]
      exact zero_le
    · have he:∃ j,x j∉R j:=by simpa [Set.mem_pi] using hx
      obtain ⟨j,hj⟩:=he
      rw [indicator_of_mem hx]
      have H: ∏ i,v j i (x i)=∏ i,u i (x i):=by
        apply Finset.prod_congr rfl
        intro i _
        by_cases h:i=j
        · subst i
          simp [v,indicator_of_mem (show x j∈(R j)ᶜ from hj)]
        · simp [v,h]
      rw [←H]
      exact Finset.single_le_sum (f:=fun j:Fin d=>∏ i,v j i (x i)) (fun i _=>zero_le) (Finset.mem_univ j)
  rw [←lintegral_indicator (MeasurableSet.pi (Set.to_countable univ) (fun i _=>hR i)).compl]
  calc
    _≤∫⁻ x:Fin d→X,∑ j,∏ i,v j i (x i) ∂muPi:=lintegral_mono hpoint
    _=∑ j,∫⁻ x:Fin d→X,∏ i,v j i (x i) ∂muPi:=lintegral_finsetSum _ (fun j _=>measurable_pi_prod _ (hv j))
    _≤∑ j:Fin d,δ*C^(d-1)*(∏ i,a i):=by
      apply Finset.sum_le_sum
      intro j _
      rw [lintegral_fin_prod μ _ (hv j)]
      calc
        _≤∏ i, (if i=j then δ else C)*a i:=by
          apply Finset.prod_le_prod'
          intro i _
          by_cases h:i=j
          · subst i
            simpa [v,lintegral_indicator (hR j).compl] using hTail j
          · simpa [v,h] using hMass i
        _=_:=by
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j),show (if j=j then δ else C)=δ by simp]
          rw [show (∏ i∈Finset.univ.erase j,(if i=j then δ else C))=C^(d-1) by
            calc
              _=∏ i∈Finset.univ.erase j,C:=Finset.prod_congr rfl (fun i hi=>if_neg (Finset.mem_erase.mp hi).1)
              _=_:=by simp [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j)]]
          ac_rfl
    _=_:=by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ac_rfl
end
end R466

end

/-! ## R466.ActualSigns -/

@[expose] public section

/-! Actual independent uniform signs on every finite index family. -/
namespace R466
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000

abbrev SignFamily (ι:Type*) := ι→Bool

def signValue {ι:Type*} (ε:SignFamily ι) (i:ι) : ℝ :=
  if ε i then 1 else -1

def signAverage {ι:Type*} [Fintype ι] (f:SignFamily ι→ℝ) : ℝ :=
  (∑ ε:SignFamily ι,f ε)/(Fintype.card (SignFamily ι):ℝ)

theorem sign_card_pos {ι:Type*} [Fintype ι] : 0<Fintype.card (SignFamily ι):=Fintype.card_pos_iff.mpr ⟨fun _=>true⟩

theorem signValue_sq {ι:Type*} (ε:SignFamily ι) (i:ι) :
    (signValue ε i)^2=1 := by unfold signValue;split <;> norm_num

def flipSign {ι:Type*} [DecidableEq ι] (i:ι) : SignFamily ι≃SignFamily ι where
  toFun ε j := if j=i then !ε j else ε j
  invFun ε j := if j=i then !ε j else ε j
  left_inv ε := by funext j;by_cases h:j=i<;>simp [h]
  right_inv ε := by funext j;by_cases h:j=i<;>simp [h]

theorem signValue_flip_self {ι:Type*} [DecidableEq ι] (i:ι) (ε:SignFamily ι) :
    signValue (flipSign i ε) i= -signValue ε i := by
  cases h:ε i <;> simp [signValue,flipSign,h]

theorem signValue_flip_other {ι:Type*} [DecidableEq ι] {i j:ι} (h:j≠i) (ε:SignFamily ι) :
    signValue (flipSign i ε) j=signValue ε j := by simp [signValue,flipSign,h]

theorem signAverage_covariance {ι:Type*} [Fintype ι] (i j:ι) :
    signAverage (fun ε=>signValue ε i*signValue ε j)=if i=j then 1 else 0 := by
  classical
  have hN:(Fintype.card (SignFamily ι):ℝ)≠0:=by exact_mod_cast (sign_card_pos (ι:=ι)).ne'
  by_cases he:i=j
  · subst j
    rw [if_pos rfl]
    unfold signAverage
    have h:∀ ε:SignFamily ι,signValue ε i*signValue ε i=1:=by intro ε;rw [←pow_two,signValue_sq]
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,div_self hN]
  · rw [if_neg he]
    unfold signAverage
    have hs:∑ ε:SignFamily ι,signValue ε i*signValue ε j= -(∑ ε:SignFamily ι,signValue ε i*signValue ε j) := by
      calc
        _=∑ ε:SignFamily ι,signValue (flipSign i ε) i*signValue (flipSign i ε) j:=
          (Equiv.sum_comp (flipSign i) (fun ε=>signValue ε i*signValue ε j)).symm
        _=_:=by simp only [signValue_flip_self,signValue_flip_other (Ne.symm he),neg_mul,Finset.sum_neg_distrib]
    have h:∑ ε:SignFamily ι,signValue ε i*signValue ε j=0:=by linarith
    rw [h,zero_div]

theorem signAverage_add {ι:Type*} [Fintype ι] (f g:SignFamily ι→ℝ) :
    signAverage (fun ε=>f ε+g ε)=signAverage f+signAverage g := by
  simp only [signAverage,Finset.sum_add_distrib,add_div]

theorem signAverage_mul_const {ι:Type*} [Fintype ι] (f:SignFamily ι→ℝ) (a:ℝ) :
    signAverage (fun ε=>f ε*a)=signAverage f*a := by
  simp only [signAverage,←Finset.sum_mul]
  ring

theorem signAverage_sum {ι κ:Type*} [Fintype ι] [Fintype κ] (f:κ→SignFamily ι→ℝ) :
    signAverage (fun ε=>∑ j:κ,f j ε)=∑ j:κ,signAverage (f j) := by
  unfold signAverage
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem signAverage_real_square {ι:Type*} [Fintype ι] (v:ι→ℝ):
    signAverage (fun ε=>(∑ i:ι,signValue ε i*v i)^2)=∑ i:ι,(v i)^2 := by
  classical
  calc
    _=signAverage (fun ε=>∑ i:ι,∑ j:ι,(signValue ε i*signValue ε j)*(v i*v j)):=by
      congr 1
      funext ε
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=∑ i:ι,∑ j:ι,signAverage (fun ε=>(signValue ε i*signValue ε j)*(v i*v j)):=by
      rw [signAverage_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact signAverage_sum _
    _=∑ i:ι,(v i)^2:=by
      apply Finset.sum_congr rfl
      intro i _
      simp only [signAverage_mul_const,signAverage_covariance]
      rw [Finset.sum_eq_single i]
      · simp [pow_two]
      · intro j hj hji;simp [Ne.symm hji]
      · simp

def signedSynthesis {ι:Type*} [Fintype ι] (v:ι→ℂ) (ε:SignFamily ι):ℂ :=
  ∑ i:ι,(signValue ε i:ℂ)*v i

theorem complex_norm_sq (z:ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem signAverage_complex_square {ι:Type*} [Fintype ι] (v:ι→ℂ):
    signAverage (fun ε=>‖signedSynthesis v ε‖^2)=∑ i:ι,‖v i‖^2 := by
  have h : ∀ ε:SignFamily ι,‖signedSynthesis v ε‖^2=
        (∑ i:ι,signValue ε i*(v i).re)^2+(∑ i:ι,signValue ε i*(v i).im)^2 := by
    intro ε
    rw [complex_norm_sq]
    simp [signedSynthesis,Complex.mul_re,Complex.mul_im]
  simp only [h,signAverage_add,signAverage_real_square,complex_norm_sq,Finset.sum_add_distrib]

theorem signAverage_concave {ι:Type*} [Fintype ι] (f:SignFamily ι→ℝ) (hf:∀ ε,0≤f ε)
    {r:ℝ} (hr:0≤r) (hr':r≤1) :
    signAverage (fun ε=>f ε^r)≤(signAverage f)^r := by
  classical
  let N:ℝ:=Fintype.card (SignFamily ι)
  have hN:0<N:=by dsimp [N]; exact_mod_cast sign_card_pos (ι:=ι)
  have h := (Real.concaveOn_rpow hr hr').le_map_sum (t:=Finset.univ)
    (w:=fun _ : SignFamily ι=>N⁻¹) (p:=f)
    (fun _ _=>inv_nonneg.mpr hN.le)
    (by simp [N,nsmul_eq_mul,hN.ne'])
    (fun ε _=>hf ε)
  simp only [smul_eq_mul,←Finset.mul_sum] at h
  simpa only [signAverage,div_eq_mul_inv,mul_comm] using h

theorem signAverage_subquadratic {ι:Type*} [Fintype ι] (v:ι→ℂ)
    {q:ℝ} (hq:0<q) (hq2:q≤2) :
    signAverage (fun ε=>‖signedSynthesis v ε‖^q) ≤ (∑ i:ι,‖v i‖^2)^(q/2) := by
  have h:=signAverage_concave (fun ε=>‖signedSynthesis v ε‖^2)
    (fun _=>sq_nonneg _) (show 0≤q/2 by positivity) (show q/2≤1 by linarith)
  rw [signAverage_complex_square] at h
  have he:∀ ε:SignFamily ι,(‖signedSynthesis v ε‖^2)^(q/2)=‖signedSynthesis v ε‖^q:=by
    intro ε
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  simpa only [he] using h

end
end R466

end

/-! ## R466.ActualLocalization -/

@[expose] public section

/-! Lemma 3.1 (actual measure-theoretic random-sign localization).
First all analytic inequalities in the genuine real integrals, then
the geometric mass estimate, with arbitrary finite families. -/
namespace R466
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def kernelAmplitude {ι X:Type*} (q:ℝ) (v:ι→X→ℂ) (i:ι) (x:X) : ℝ := ‖v i x‖^q

def amplitudeMax {ι X:Type*} [Fintype ι] [Nonempty ι] (q:ℝ) (v:ι→X→ℂ) (x:X):ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>kernelAmplitude q v i x)

def amplitudeSum {ι X:Type*} [Fintype ι] (q:ℝ) (v:ι→X→ℂ) (x:X):ℝ :=
  ∑ i:ι,kernelAmplitude q v i x

theorem amplitude_nonneg {ι X:Type*} (q:ℝ) (v:ι→X→ℂ) (i:ι) (x:X):0≤kernelAmplitude q v i x:=
  Real.rpow_nonneg (norm_nonneg _) _

theorem amplitude_le_max {ι X:Type*} [Fintype ι] [Nonempty ι] (q:ℝ) (v:ι→X→ℂ) (i:ι) (x:X):
    kernelAmplitude q v i x≤amplitudeMax q v x :=
  Finset.le_sup' (fun j=>kernelAmplitude q v j x) (Finset.mem_univ i)

theorem amplitudeMax_nonneg {ι X:Type*} [Fintype ι] [Nonempty ι] (q:ℝ) (v:ι→X→ℂ) (x:X):
    0≤amplitudeMax q v x:=
  (amplitude_nonneg q v (Classical.arbitrary ι) x).trans (amplitude_le_max q v _ x)

theorem amplitudeMax_le_sum {ι X:Type*} [Fintype ι] [Nonempty ι] (q:ℝ) (v:ι→X→ℂ) (x:X):
    amplitudeMax q v x≤amplitudeSum q v x := by
  unfold amplitudeMax amplitudeSum
  apply Finset.sup'_le
  intro i hi
  exact Finset.single_le_sum (fun j _=>amplitude_nonneg q v j x) hi

theorem actual_pointwise_localization {ι X:Type*} [Fintype ι] [Nonempty ι]
    (v:ι→X→ℂ) {q:ℝ} (hq:0<q) (hq2:q<2) (x:X) :
    signAverage (fun ε=>‖signedSynthesis (fun i=>v i x) ε‖^q) ≤
      (amplitudeMax q v x)^(1-q/2)*(amplitudeSum q v x)^(q/2) := by
  let M:=amplitudeMax q v x
  let W:=amplitudeSum q v x
  have hM:0≤M:=amplitudeMax_nonneg q v x
  have hW:0≤W:=hM.trans (amplitudeMax_le_sum q v x)
  have hq2p:0<q/2:=by positivity
  have hβ:0<1-q/2:=by linarith
  have hγ:0≤2/q-1:=by rw [sub_nonneg,le_div_iff₀ hq,one_mul];linarith
  have hsum: ∑ i:ι,‖v i x‖^2≤M^(2/q-1)*W := by
    unfold W amplitudeSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let u:=kernelAmplitude q v i x
    have hu:0≤u:=amplitude_nonneg q v i x
    have hle:u≤M:=amplitude_le_max q v i x
    have he:‖v i x‖^2=u^(2/q) := by
      unfold u kernelAmplitude
      rw [←Real.rpow_mul (norm_nonneg _),←Real.rpow_natCast]
      congr 1
      field_simp <;> norm_num
    rw [he,show 2/q=(2/q-1)+1 by ring,Real.rpow_add_one' hu (by linarith)]
    rw [add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu hle hγ) hu
  calc
    _≤(∑ i:ι,‖v i x‖^2)^(q/2):=signAverage_subquadratic _ hq hq2.le
    _≤(M^(2/q-1)*W)^(q/2):=Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) hsum hq2p.le
    _=M^(1-q/2)*W^(q/2):=by
      rw [Real.mul_rpow (Real.rpow_nonneg hM _) hW,←Real.rpow_mul hM]
      congr 2
      field_simp

theorem measurable_amplitudeMax {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (q:ℝ) (v:ι→X→ℂ) (hv:∀ i,Measurable (v i)) : Measurable (amplitudeMax q v) := by
  convert Finset.measurable_sup' (s:=Finset.univ) Finset.univ_nonempty
    (f:=kernelAmplitude q v) (fun i _=>(hv i).norm.pow_const q) using 1
  funext x
  exact (Finset.sup'_apply _ _ _).symm

theorem integrable_amplitudeSum {ι X:Type*} [Fintype ι] [MeasurableSpace X]
    (μ:Measure X) (q:ℝ) (v:ι→X→ℂ) (hv:∀ i,Integrable (kernelAmplitude q v i) μ) :
    Integrable (amplitudeSum q v) μ :=
  integrable_finsetSum _ (fun i _=>hv i)

theorem integrable_amplitudeMax {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (μ:Measure X) (q:ℝ) (v:ι→X→ℂ)
    (hm:∀ i,Measurable (v i)) (hv:∀ i,Integrable (kernelAmplitude q v i) μ) :
    Integrable (amplitudeMax q v) μ := by
  apply (integrable_amplitudeSum μ q v hv).mono' (measurable_amplitudeMax q v hm).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (amplitudeMax_nonneg q v x)];exact amplitudeMax_le_sum q v x)

/-- Genuine mixed-power Hölder bound for nonnegative integrable functions.
No finite ambient total mass assumption. -/
theorem actual_mixed_power_integral {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (M W:X→ℝ) (hM:Integrable M μ) (hW:Integrable W μ)
    (hMn:∀ x,0≤M x) (hWn:∀ x,0≤W x)
    {α β:ℝ} (ha:0<α) (hb:0<β) (hab:α+β=1) :
    Integrable (fun x=>M x^β * W x^α) μ ∧
    (∫ x,M x^β*W x^α ∂μ)≤(∫ x,M x ∂μ)^β*(∫ x,W x ∂μ)^α := by
  have ha1:α<1:=by linarith
  have hb1:β<1:=by linarith
  have hbr: (1/β : ℝ).HolderConjugate (1/α) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hb).mpr hb1,?_⟩
    field_simp
    linarith
  have hMp:MemLp (fun x=>M x^β) (ENNReal.ofReal (1/β)) μ:=by
    apply (integrable_norm_rpow_iff ((hM.aestronglyMeasurable.aemeasurable.pow_const β).aestronglyMeasurable)
      (show ENNReal.ofReal (1/β)≠0 from ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    convert hM using 1
    funext x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hMn x) _),←Real.rpow_mul (hMn x),show β*(1/β)=1 by field_simp,Real.rpow_one]
  have hWp:MemLp (fun x=>W x^α) (ENNReal.ofReal (1/α)) μ:=by
    apply (integrable_norm_rpow_iff ((hW.aestronglyMeasurable.aemeasurable.pow_const α).aestronglyMeasurable)
      (show ENNReal.ofReal (1/α)≠0 from ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    convert hW using 1
    funext x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hWn x) _),←Real.rpow_mul (hWn x),show α*(1/α)=1 by field_simp,Real.rpow_one]
  have hI:Integrable (fun x=>M x^β * W x^α) μ:=by
    apply ((hM.const_mul β).add (hW.const_mul α)).mono' (hMp.aestronglyMeasurable.mul hWp.aestronglyMeasurable)
    exact ae_of_all _ (fun x=>by
      change ‖M x^β * W x^α‖≤β*M x+α*W x
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hMn x) _) (Real.rpow_nonneg (hWn x) _))]
      exact Real.geom_mean_le_arith_mean2_weighted hb.le ha.le (hMn x) (hWn x) (by linarith))
  refine ⟨hI,?_⟩
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg hbr (ae_of_all _ (fun x=>Real.rpow_nonneg (hMn x) β))
    (ae_of_all _ (fun x=>Real.rpow_nonneg (hWn x) α)) hMp hWp
  have heM:∀ x,(M x^β)^(1/β)=M x:=by intro x;rw [←Real.rpow_mul (hMn x),show β*(1/β)=1 by field_simp,Real.rpow_one]
  have heW:∀ x,(W x^α)^(1/α)=W x:=by intro x;rw [←Real.rpow_mul (hWn x),show α*(1/α)=1 by field_simp,Real.rpow_one]
  simpa only [heM,heW,one_div_div,div_one] using H

end
end R466

end

/-! ## R466.ActualPacking -/

@[expose] public section

namespace R466
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem signed_power_integrable {ι X:Type*} [Fintype ι] [MeasurableSpace X]
    (μ:Measure X) (v:ι→X→ℂ) {q:ℝ} (hq:0<q)
    (hv:∀ i,MemLp (v i) (ENNReal.ofReal q) μ) (ε:SignFamily ι) :
    Integrable (fun x=>‖signedSynthesis (fun i=>v i x) ε‖^q) μ := by
  have hq0:ENNReal.ofReal q≠0:=ENNReal.ofReal_ne_zero_iff.mpr hq
  have hmem:MemLp (fun x=>signedSynthesis (fun i=>v i x) ε) (ENNReal.ofReal q) μ:=by
    unfold signedSynthesis
    exact memLp_finsetSum _ (fun i _=>(hv i).const_mul (signValue ε i:ℂ))
  simpa only [ENNReal.toReal_ofReal hq.le] using hmem.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top

theorem signAverage_integral {ι X:Type*} [Fintype ι] [MeasurableSpace X]
    (μ:Measure X) (f:SignFamily ι→X→ℝ) (hf:∀ ε,Integrable (f ε) μ) :
    (∫ x,signAverage (fun ε=>f ε x) ∂μ)=signAverage (fun ε=>∫ x,f ε x ∂μ) := by
  simp only [signAverage,div_eq_mul_inv]
  rw [integral_mul_const,integral_finsetSum _ (fun ε _=>hf ε)]

theorem actual_amplitude_mass_lower {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (μ:Measure X) (v:ι→X→ℂ) {q c A0:ℝ} (hq:1<q) (hq2:q<2)
    (hc:0<c) (hA0:0<A0)
    (hm:∀ i,Measurable (v i)) (hv:∀ i,MemLp (v i) (ENNReal.ofReal q) μ)
    (a:ι→ℝ) (ha:∀ i,0<a i)
    (hMass:∀ i,(∫ x,kernelAmplitude q v i x ∂μ)≤A0*a i)
    (hSign:c*(∑ i,a i)≤signAverage (fun ε=>∫ x,‖signedSynthesis (fun i=>v i x) ε‖^q ∂μ)) :
    let β:=1-q/2
    let η:=(c*A0^(-q/2))^(1/β)
    η*(∑ i,a i)≤∫ x,amplitudeMax q v x ∂μ := by
  let α:=q/2
  let β:=1-α
  let M:=amplitudeMax q v
  let W:=amplitudeSum q v
  let A:=∑ i,a i
  have hp:0<q:=by linarith
  have hα:0<α:=by dsimp [α];positivity
  have hβ:0<β:=by dsimp [β,α];linarith
  have hab:α+β=1:=by dsimp [β];ring
  have hA:0<A:=Finset.sum_pos (fun i _=>ha i) Finset.univ_nonempty
  have hu:∀ i,Integrable (kernelAmplitude q v i) μ:=by
    intro i
    change Integrable (fun x => ‖v i x‖ ^ q) μ
    have h := (hv i).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at h
    exact h
  have hM:=integrable_amplitudeMax μ q v hm hu
  have hW:=integrable_amplitudeSum μ q v hu
  have hMn:∀ x,0≤M x:=amplitudeMax_nonneg q v
  have hWn:∀ x,0≤W x:=fun x=>Finset.sum_nonneg (fun _ _=>amplitude_nonneg _ _ _ _)
  obtain ⟨hInt,hHolder⟩:=actual_mixed_power_integral μ M W hM hW hMn hWn hα hβ hab
  have hIntSign:Integrable (fun x=>signAverage (fun ε=>‖signedSynthesis (fun i=>v i x) ε‖^q)) μ:=by
    unfold signAverage
    exact (integrable_finsetSum _ (fun ε _=>signed_power_integrable μ v hp hv ε)).div_const _
  have h1:c*A≤(∫ x,M x ∂μ)^β*(∫ x,W x ∂μ)^α:=by
    calc
      _≤signAverage (fun ε=>∫ x,‖signedSynthesis (fun i=>v i x) ε‖^q ∂μ):=hSign
      _=∫ x,signAverage (fun ε=>‖signedSynthesis (fun i=>v i x) ε‖^q) ∂μ:=
        (signAverage_integral μ _ (fun ε=>signed_power_integrable μ v hp hv ε)).symm
      _≤∫ x,M x^β*W x^α ∂μ:=integral_mono hIntSign hInt (fun x=>actual_pointwise_localization v hp hq2 x)
      _≤_:=hHolder
  have hWmass:(∫ x,W x ∂μ)≤A0*A:=by
    unfold W amplitudeSum A
    rw [integral_finsetSum _ (fun i _=>hu i),Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>hMass i)
  let I:=∫ x,M x ∂μ
  have hI:0≤I:=integral_nonneg hMn
  have h2:c*A≤I^β*(A0*A)^α:=h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg hWn) hWmass hα.le) (Real.rpow_nonneg hI _))
  let η:ℝ:=(c*A0^(-α))^(1/β)
  have hη:0<η:=Real.rpow_pos_of_pos (mul_pos hc (Real.rpow_pos_of_pos hA0 _)) _
  have hηpow:η^β=c*A0^(-α) := by
    unfold η
    rw [←Real.rpow_mul (by positivity),one_div_mul_cancel (ne_of_gt hβ),Real.rpow_one]
  have hAfac: A^α*A^β=A:=by rw [←Real.rpow_add hA,hab,Real.rpow_one]
  have hA0fac:A0^(-α)*A0^α=1:=by rw [←Real.rpow_add hA0,neg_add_cancel,Real.rpow_zero]
  have hfac:0<(A0*A)^α:=Real.rpow_pos_of_pos (mul_pos hA0 hA) _
  have hcalc : (η*A)^β*(A0*A)^α=c*A := by
    rw [Real.mul_rpow hη.le hA.le,Real.mul_rpow hA0.le hA.le,hηpow]
    calc _=c*(A0^(-α)*A0^α)*(A^α*A^β):=by ring
      _=_:=by rw [hA0fac,hAfac,mul_one]
  have hpow:(η*A)^β≤I^β := (le_of_mul_le_mul_right (hcalc.le.trans h2) hfac)
  change (c*A0^(-q/2))^(1/(1-q/2))*A≤I
  rw [show -q/2=-(q/2) by ring]
  exact (Real.rpow_le_rpow_iff (mul_nonneg hη.le hA.le) hI hβ).mp hpow

theorem actual_amplitude_tail_bound {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (μ:Measure X) (v:ι→X→ℂ) (q:ℝ)
    (hm:∀ i,Measurable (v i)) (hv:∀ i,Integrable (kernelAmplitude q v i) μ)
    (R:ι→Set X) (hR:∀ i,MeasurableSet (R i))
    (M0 δ:ℝ) (hM0:0≤M0) (a:ι→ℝ)
    (hCap:∀ i x,kernelAmplitude q v i x≤M0)
    (hTail:∀ i,(∫ x in (R i)ᶜ,kernelAmplitude q v i x ∂μ)≤δ*a i)
    (hFin:μ (⋃ i,R i)≠∞) :
    ∫ x,amplitudeMax q v x ∂μ≤M0*μ.real (⋃ i,R i)+δ*(∑ i,a i) := by
  classical
  let S:=⋃ i,R i
  let g:X→ℝ:=fun x=>S.indicator (fun _=>M0) x
  let w:ι→X→ℝ:=fun i=>(R i)ᶜ.indicator (kernelAmplitude q v i)
  have hS:MeasurableSet S:=MeasurableSet.iUnion hR
  haveI : IsFiniteMeasure (μ.restrict S):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter];exact lt_top_iff_ne_top.mpr hFin⟩
  have hg:Integrable g μ:=(integrable_indicator_iff hS).mpr (integrable_const M0)
  have hw:∀ i,Integrable (w i) μ:=fun i=>(hv i).indicator (hR i).compl
  have hI:Integrable (fun x=>g x+∑ i,w i x) μ:=hg.add (integrable_finsetSum _ (fun i _=>hw i))
  have hpoint:∀ x,amplitudeMax q v x≤g x+∑ i,w i x:=by
    intro x
    by_cases hx:x∈S
    · have hgg:g x=M0:=indicator_of_mem hx _
      rw [hgg]
      have hsum:0≤∑ i,w i x:=Finset.sum_nonneg (fun i _=>indicator_nonneg (fun _ _=>amplitude_nonneg _ _ _ _) _)
      have hmax:amplitudeMax q v x≤M0:=Finset.sup'_le _ _ (fun i _=>hCap i x)
      linarith
    · have hgg:g x=0:=indicator_of_notMem hx _
      rw [hgg,zero_add]
      have he:∀ i,w i x=kernelAmplitude q v i x:=by
        intro i
        apply indicator_of_mem
        exact fun hi=>hx (mem_iUnion.mpr ⟨i,hi⟩)
      simp only [he]
      exact amplitudeMax_le_sum q v x
  calc
    _≤∫ x,g x+∑ i,w i x ∂μ:=integral_mono (integrable_amplitudeMax μ q v hm hv) hI hpoint
    _=M0*μ.real S+∑ i,∫ x in (R i)ᶜ,kernelAmplitude q v i x ∂μ:=by
      rw [integral_add hg (integrable_finsetSum _ (fun i _=>hw i)),integral_finsetSum _ (fun i _=>hw i)]
      rw [show ∫ x,g x ∂μ=M0*μ.real S by rw [integral_indicator_const _ hS];simp [smul_eq_mul,mul_comm]]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact integral_indicator (hR i).compl
    _≤_:=by rw [Finset.mul_sum];exact add_le_add_right (Finset.sum_le_sum (fun i _=>hTail i)) _

/-- Version 3 Lemma 3.1: arbitrary actual measure space, precise
constant M0/(η−δ), real masses represented in ENNReal if the union has
infinite measure. Measurable and integrable hypotheses express the
original finite integrals, not an assumed packing bound. -/
theorem actual_random_sign_localization {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (μ:Measure X) (v:ι→X→ℂ) {q c A0 M0 δ:ℝ}
    (hq:1<q) (hq2:q<2) (hc:0<c) (hA0:0<A0) (hM0:0<M0)
    (hm:∀ i,Measurable (v i)) (hv:∀ i,MemLp (v i) (ENNReal.ofReal q) μ)
    (a:ι→ℝ) (ha:∀ i,0<a i)
    (R:ι→Set X) (hR:∀ i,MeasurableSet (R i))
    (hMass:∀ i,(∫ x,kernelAmplitude q v i x ∂μ)≤A0*a i)
    (hCap:∀ i x,kernelAmplitude q v i x≤M0)
    (hTail:∀ i,(∫ x in (R i)ᶜ,kernelAmplitude q v i x ∂μ)≤δ*a i)
    (hSign:c*(∑ i,a i)≤signAverage (fun ε=>∫ x,‖signedSynthesis (fun i=>v i x) ε‖^q ∂μ))
    (hδ:δ<(c*A0^(-q/2))^(1/(1-q/2))) :
    ENNReal.ofReal (∑ i,a i)≤ENNReal.ofReal (M0/((c*A0^(-q/2))^(1/(1-q/2))-δ))*μ (⋃ i,R i) := by
  let η:ℝ:=(c*A0^(-q/2))^(1/(1-q/2))
  have hηδ:0<η-δ:=sub_pos.mpr hδ
  have hconst:0<M0/(η-δ):=div_pos hM0 hηδ
  by_cases hFin:μ (⋃ i,R i)=∞
  · rw [hFin,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hconst)]
    exact le_top
  · have hu:∀ i,Integrable (kernelAmplitude q v i) μ:=by
      intro i
      have hp:0<q:=by linarith
      change Integrable (fun x => ‖v i x‖ ^ q) μ
      have h := (hv i).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp.le] at h
      exact h
    have hl:=actual_amplitude_mass_lower μ v hq hq2 hc hA0 hm hv a ha hMass hSign
    have ht:=actual_amplitude_tail_bound μ v q hm hu R hR M0 δ hM0.le a hCap hTail hFin
    have hA:0≤∑ i,a i:=Finset.sum_nonneg (fun i _=>(ha i).le)
    have hh:(∑ i,a i)≤M0/(η-δ)*μ.real (⋃ i,R i):=by
      rw [div_mul_eq_mul_div,le_div_iff₀ hηδ]
      have h:=hl.trans ht
      change η*(∑ i,a i)≤_ at h
      nlinarith
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by rw [ENNReal.ofReal_mul hconst.le,Measure.real,ENNReal.ofReal_toReal hFin])

end
end R466

end

/-! ## R466.ActualNormalizedKernels -/

@[expose] public section
namespace R466
open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def oneNormalizedKernel (z w:ℂ):ℂ:= (↑((1-‖z‖^2):ℝ):ℂ)/(1-(starRingEnd ℂ) z*w)

theorem oneNormalizedKernel_measurable (z:ℂ):Measurable (oneNormalizedKernel z):=by
  unfold oneNormalizedKernel
  exact measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))

theorem circlePoint_continuous:Continuous circlePoint:=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

def hardyNormalizedKernel {d:ℕ} (z:Fin d→ℂ) (ξ:Fin d→Torus1):ℂ:=
  ∏ j,oneNormalizedKernel (z j) (circlePoint (ξ j))

def bergmanNormalizedKernel {d:ℕ} (z:Fin d→ℂ) (w:Fin d→ℂ):ℂ:=
  ∏ j,(ball (0:ℂ) 1).indicator (fun w=>(oneNormalizedKernel (z j) w)^2) (w j)

theorem hardyNormalizedKernel_measurable {d:ℕ} (z:Fin d→ℂ):Measurable (hardyNormalizedKernel z):=
  Finset.measurable_prod _ (fun j _=>(oneNormalizedKernel_measurable (z j)).comp
    (circlePoint_continuous.measurable.comp (measurable_pi_apply j)))

theorem bergmanNormalizedKernel_measurable {d:ℕ} (z:Fin d→ℂ):Measurable (bergmanNormalizedKernel z):=
  Finset.measurable_prod _ (fun j _=>(((oneNormalizedKernel_measurable (z j)).pow_const 2).indicator measurableSet_ball).comp (measurable_pi_apply j))

theorem ennreal_power_norm_prod {ι:Type*} [Fintype ι] (f:ι→ℂ) {q:ℝ} (hq:0≤q):
    ENNReal.ofReal (‖∏ j,f j‖^q)=∏ j,(ENNReal.ofReal ‖f j‖)^q := by
  rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq,norm_prod]
  classical
  have h:∀ s:Finset ι, (ENNReal.ofReal (∏ j∈s,‖f j‖))^q=∏ j∈s,(ENNReal.ofReal ‖f j‖)^q:=by
    intro s
    induction s using Finset.induction_on with
    | empty=>simp
    | insert j s hj ih=>
      rw [Finset.prod_insert hj,Finset.prod_insert hj,ENNReal.ofReal_mul (norm_nonneg _),ENNReal.mul_rpow_of_nonneg _ _ hq,ih]
  exact h _

theorem hardyKernel_product {d:ℕ} (q:ℝ) (hq:0≤q) (z:Fin d→ℂ) (ξ:Fin d→Torus1):
    ENNReal.ofReal (‖hardyNormalizedKernel z ξ‖^q)=∏ j,hardyKernelAmplitude q (z j) (ξ j):=
  ennreal_power_norm_prod _ hq

theorem bergmanKernel_product {d:ℕ} (q:ℝ) (hq:0<q) (z w:Fin d→ℂ):
    ENNReal.ofReal (‖bergmanNormalizedKernel z w‖^q)=∏ j,bergmanKernelAmplitude q (z j) (w j):=by
  rw [bergmanNormalizedKernel,ennreal_power_norm_prod _ hq.le]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hw:w j∈ball (0:ℂ) 1
  · rw [bergmanKernelAmplitude,indicator_of_mem hw,indicator_of_mem hw,norm_pow,ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num [oneNormalizedKernel,diskRatio]
  · simp [bergmanKernelAmplitude,indicator_of_notMem hw,ENNReal.zero_rpow_of_pos hq]

theorem hardyKernelAmplitude_measurable (q:ℝ) (z:ℂ):Measurable (hardyKernelAmplitude q z):=
  (((oneNormalizedKernel_measurable z).comp circlePoint_continuous.measurable).norm.ennreal_ofReal).pow_const q

theorem bergmanKernelAmplitude_measurable (q:ℝ) (z:ℂ):Measurable (bergmanKernelAmplitude q z):=
  ((oneNormalizedKernel_measurable z).norm.ennreal_ofReal.pow_const _).indicator measurableSet_ball

def oneWeight (z:ℂ):ℝ:=1-‖z‖^2
theorem oneWeight_pos (z:ℂ) (hz:‖z‖<1):0<oneWeight z:=by unfold oneWeight;nlinarith [norm_nonneg z]
theorem oneWeight_ge_height (z:ℂ) (hz:‖z‖<1):1-‖z‖≤oneWeight z:=by
  unfold oneWeight
  nlinarith [mul_nonneg (norm_nonneg z) (show 0≤1-‖z‖ from by linarith)]

/-- True geometric decay coefficient: q>1 is essential. -/
theorem hardy_tail_ratio (q:ℝ) (hq:1<q):(2:ℝ≥0∞)*(2:ℝ≥0∞)^(-q)<1 := by
  rw [show (2:ℝ≥0∞)*(2:ℝ≥0∞)^(-q)=(2:ℝ≥0∞)^(1+(-q)) by rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num),ENNReal.rpow_one]]
  have H:=ENNReal.rpow_lt_rpow_of_exponent_lt (x:=(2:ℝ≥0∞)) (by norm_num) (by norm_num)
    (show 1+(-q)<0 by linarith)
  simpa using H

theorem bergman_tail_ratio (q:ℝ) (hq:1<q):(4:ℝ≥0∞)*(2:ℝ≥0∞)^(-(2*q))<1 := by
  rw [show (4:ℝ≥0∞)=(2:ℝ≥0∞)^(2:ℝ) by rw [show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast];norm_num,
    ←ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  have H:=ENNReal.rpow_lt_rpow_of_exponent_lt (x:=(2:ℝ≥0∞)) (by norm_num) (by norm_num)
    (show 2+(-(2*q))<0 by linarith)
  simpa using H

def hardyC (q:ℝ):ℝ≥0∞:= (ENNReal.ofReal 4)^q*2*(1+2*(1-2*(2:ℝ≥0∞)^(-q))⁻¹)
def bergmanC (q:ℝ):ℝ≥0∞:= (ENNReal.ofReal 4)^(2*q)*(1+4*(1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹)
theorem hardyC_finite (q:ℝ) (hq:1<q):hardyC q≠∞:=by
  have hi: (1-2*(2:ℝ≥0∞)^(-q))⁻¹≠∞:=ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr (hardy_tail_ratio q hq)))
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)) (by norm_num))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) hi⟩)

theorem bergmanC_finite (q:ℝ) (hq:1<q):bergmanC q≠∞:=by
  have hi: (1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹≠∞:=ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr (bergman_tail_ratio q hq)))
  exact ENNReal.mul_ne_top
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) hi⟩)

theorem hardy_one_mass (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1):
    (∫⁻ ξ,hardyKernelAmplitude q z ξ)≤hardyC q*ENNReal.ofReal (oneWeight z) := by
  obtain ⟨θ,hθ⟩:=circle_angle_exists z
  have H:=hardy_one_kernel_integral q hq z hz θ hθ
  calc
    _≤_:=H
    _=hardyC q*ENNReal.ofReal (1-‖z‖):=by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),show ENNReal.ofReal 2=2 by norm_num]
      unfold hardyC
      rw [mul_add,mul_one,add_mul]
      ac_rfl
    _≤_:=mul_le_mul_right (ENNReal.ofReal_le_ofReal (oneWeight_ge_height z hz)) _

theorem hardy_one_tail (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (θ:Torus1)
    (hθ:z=(↑‖z‖:ℂ)*circlePoint θ) (N:ℕ):
    (∫⁻ ξ in (closedBall θ ((2:ℝ)^N*(1-‖z‖)))ᶜ,hardyKernelAmplitude q z ξ)≤
      hardyC q*(2*(2:ℝ≥0∞)^(-q))^N*ENNReal.ofReal (oneWeight z):=by
  have H:=hardy_one_kernel_tail q hq z hz θ hθ N
  calc
    _≤_:=H
    _=((ENNReal.ofReal 4)^q*2*(2*(1-2*(2:ℝ≥0∞)^(-q))⁻¹))*(2*(2:ℝ≥0∞)^(-q))^N*ENNReal.ofReal (1-‖z‖):=by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),show ENNReal.ofReal 2=2 by norm_num]
      ac_rfl
    _≤_:=by
      apply mul_le_mul'
      · apply mul_le_mul_left
        unfold hardyC
        exact mul_le_mul_right le_add_self _
      · exact ENNReal.ofReal_le_ofReal (oneWeight_ge_height z hz)

theorem bergman_one_mass (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1):
    (∫⁻ w,bergmanKernelAmplitude q z w ∂areaMeasure)≤bergmanC q*ENNReal.ofReal ((oneWeight z)^2):=by
  calc
    _≤_:=bergman_one_kernel_integral q hq z hz
    _=bergmanC q*ENNReal.ofReal ((1-‖z‖)^2):=by unfold bergmanC;rw [mul_add,mul_one,add_mul];ac_rfl
    _≤_:=mul_le_mul_right (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by linarith) (oneWeight_pos z hz).le).mpr (oneWeight_ge_height z hz))) _

theorem bergman_one_tail (q:ℝ) (hq:1<q) (z:ℂ) (hz:‖z‖<1) (N:ℕ):
    (∫⁻ w in (closedBall z ((2:ℝ)^N*(1-‖z‖)))ᶜ,bergmanKernelAmplitude q z w ∂areaMeasure)≤
      bergmanC q*(4*(2:ℝ≥0∞)^(-(2*q)))^N*ENNReal.ofReal ((oneWeight z)^2):=by
  calc
    _≤_:=bergman_one_kernel_tail q hq z hz N
    _=((ENNReal.ofReal 4)^(2*q)*(4*(1-4*(2:ℝ≥0∞)^(-(2*q)))⁻¹))*(4*(2:ℝ≥0∞)^(-(2*q)))^N*ENNReal.ofReal ((1-‖z‖)^2):=by ac_rfl
    _≤_:=by
      apply mul_le_mul'
      · apply mul_le_mul_left
        unfold bergmanC
        exact mul_le_mul_right le_add_self _
      · exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by linarith) (oneWeight_pos z hz).le).mpr (oneWeight_ge_height z hz))
end
end R466

end

/-! ## R466.ActualProductPacking -/

@[expose] public section
namespace R466
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem ennreal_ofReal_prod_nonneg {ι:Type*} [Fintype ι] (a:ι→ℝ) (ha:∀ i,0≤a i):
    ENNReal.ofReal (∏ i,a i)=∏ i,ENNReal.ofReal (a i) := by
  classical
  have H:∀ s:Finset ι,ENNReal.ofReal (∏ i∈s,a i)=∏ i∈s,ENNReal.ofReal (a i):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>simp
    | insert j s hj ih=>rw [Finset.prod_insert hj,Finset.prod_insert hj,ENNReal.ofReal_mul (ha j),ih]
  exact H _

theorem power_mass_to_memLp {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (v:X→ℂ) (hv:Measurable v) {q:ℝ} (hq:0<q)
    (hMass:(∫⁻ x,ENNReal.ofReal (‖v x‖^q) ∂μ)<∞):
    MemLp v (ENNReal.ofReal q) μ:=by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hq)
    ENNReal.ofReal_ne_top hv.aestronglyMeasurable,ENNReal.toReal_ofReal hq.le]
  have h:∀ x,‖v x‖ₑ^q=ENNReal.ofReal (‖v x‖^q):=fun x=>by
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  simpa only [h] using hMass

theorem real_power_mass_bound {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (v:X→ℂ) (hv:Measurable v) {q:ℝ} (hq:0<q) (A:ℝ≥0∞) (hA:A≠∞)
    (hMass:(∫⁻ x,ENNReal.ofReal (‖v x‖^q) ∂μ)≤A):
    (∫ x,‖v x‖^q ∂μ)≤A.toReal:=by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x=>Real.rpow_nonneg (norm_nonneg _) _)) ((hv.norm.pow_const q).aestronglyMeasurable)]
  exact ENNReal.toReal_mono hA hMass

theorem choose_product_tail_index {q c C ρ:ℝ} (hq:1<q) (hq2:q<2) (hc:0<c)
    (hC:0<C) (hρ:0≤ρ) (hρ1:ρ<1) (d:ℕ):
    ∃ N:ℕ,(d:ℝ)*C^d*ρ^N<(c*(C^d)^(-q/2))^(1/(1-q/2)) := by
  have hη:0<(c*(C^d)^(-q/2))^(1/(1-q/2)):=Real.rpow_pos_of_pos (mul_pos hc (Real.rpow_pos_of_pos (pow_pos hC _) _)) _
  have ht:=((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul ((d:ℝ)*C^d))
  rw [mul_zero] at ht
  exact (ht.eventually (gt_mem_nhds hη)).exists

/-- Packing from actual signed lower synthesis and coordinate tails.
   The numerical choice of N is independent of the finite index family. -/
theorem actual_product_sign_packing {ι X:Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ] (d:ℕ) (hd:0<d)
    (v:ι→(Fin d→X)→ℂ) (hv:∀ i,Measurable (v i)) (u:ι→Fin d→X→ℝ≥0∞)
    (hu:∀ i j,Measurable (u i j)) (a:ι→Fin d→ℝ) (ha:∀ i j,0<a i j)
    (R:ι→Fin d→Set X) (hR:∀ i j,MeasurableSet (R i j))
    {q c C B ρ:ℝ} (hq:1<q) (hq2:q<2) (hc:0<c) (hC:0<C) (hB:0<B)
    (hρ:0≤ρ) (N:ℕ)
    (hfactor:∀ i x,ENNReal.ofReal (‖v i x‖^q)=∏ j,u i j (x j))
    (hCap:∀ i j x,u i j x≤ENNReal.ofReal B)
    (hMass:∀ i j,(∫⁻ x,u i j x ∂μ)≤ENNReal.ofReal C*ENNReal.ofReal (a i j))
    (hTail:∀ i j,(∫⁻ x in (R i j)ᶜ,u i j x ∂μ)≤ENNReal.ofReal (C*ρ^N)*ENNReal.ofReal (a i j))
    (hSign:c*(∑ i,∏ j,a i j)≤signAverage
      (fun ε=>∫ x,‖signedSynthesis (fun i=>v i x) ε‖^q ∂Measure.pi (fun _=>μ)))
    (hδ:(d:ℝ)*C^d*ρ^N<(c*(C^d)^(-q/2))^(1/(1-q/2))) :
    ENNReal.ofReal (∑ i,∏ j,a i j)≤
      ENNReal.ofReal (B^d/((c*(C^d)^(-q/2))^(1/(1-q/2))-(d:ℝ)*C^d*ρ^N))*
       (Measure.pi (fun _:Fin d=>μ)) (⋃ i,univ.pi (R i)):=by
  let ν:=Measure.pi (fun _:Fin d=>μ)
  let A:ι→ℝ:=fun i=>∏ j,a i j
  let δ:ℝ:=(d:ℝ)*C^d*ρ^N
  have hA:∀ i,0<A i:=fun i=>Finset.prod_pos (fun j _=>ha i j)
  have hMassE:∀ i,(∫⁻ x,ENNReal.ofReal (‖v i x‖^q) ∂ν)≤ENNReal.ofReal (C^d*A i):=by
    intro i
    simp only [hfactor]
    have H:=product_integral_bound μ (u i) (hu i) (fun j=>ENNReal.ofReal (a i j)) (ENNReal.ofReal C) (hMass i)
    rw [←ennreal_ofReal_prod_nonneg (a i) (fun j=>(ha i j).le),←ENNReal.ofReal_pow hC.le,←ENNReal.ofReal_mul (pow_nonneg hC.le _)] at H
    exact H
  have hLp:∀ i,MemLp (v i) (ENNReal.ofReal q) ν:=fun i=>
    power_mass_to_memLp ν _ (hv i) (by linarith) ((hMassE i).trans_lt ENNReal.ofReal_lt_top)
  have hTailE:∀ i,(∫⁻ x in (univ.pi (R i))ᶜ,ENNReal.ofReal (‖v i x‖^q) ∂ν)≤ENNReal.ofReal (δ*A i):=by
    intro i
    simp only [hfactor]
    have H:=product_integral_tail μ (u i) (hu i) (R i) (hR i) (fun j=>ENNReal.ofReal (a i j)) (ENNReal.ofReal C) (ENNReal.ofReal (C*ρ^N)) (hMass i) (hTail i)
    rw [←ennreal_ofReal_prod_nonneg (a i) (fun j=>(ha i j).le),←ENNReal.ofReal_pow hC.le,
      ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ←ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC.le (pow_nonneg hρ _))),
      ←ENNReal.ofReal_mul (by positivity)] at H
    have hpow:C*C^(d-1)=C^d:=by
      rw [←pow_succ',Nat.sub_add_cancel (show 1≤d from hd)]
    convert H using 2
    unfold δ
    change (d:ℝ)*C^d*ρ^N*A i=(d:ℝ)*(C*ρ^N)*C^(d-1)*A i
    rw [←hpow]
    ring
  have hcapR:∀ i x,‖v i x‖^q≤B^d:=by
    intro i x
    have H:ENNReal.ofReal (‖v i x‖^q)≤ENNReal.ofReal (B^d):=by
      rw [hfactor,ENNReal.ofReal_pow hB.le]
      calc
        _≤∏ j:Fin d,ENNReal.ofReal B:=Finset.prod_le_prod' (fun j _=>hCap i j (x j))
        _=_:=by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hB.le _)).mp H
  have hMassR:∀ i,(∫ x,‖v i x‖^q ∂ν)≤C^d*A i:=by
    intro i
    simpa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hC.le _) (hA i).le)] using
      real_power_mass_bound ν _ (hv i) (by linarith) _ ENNReal.ofReal_ne_top (hMassE i)
  have hTailR:∀ i,(∫ x in (univ.pi (R i))ᶜ,‖v i x‖^q ∂ν)≤δ*A i:=by
    intro i
    have hδ0:0≤δ:=by unfold δ;positivity
    simpa [ENNReal.toReal_ofReal (mul_nonneg hδ0 (hA i).le)] using
      real_power_mass_bound (ν.restrict (univ.pi (R i))ᶜ) _ (hv i) (by linarith) _ ENNReal.ofReal_ne_top (hTailE i)
  exact actual_random_sign_localization ν v hq hq2 hc (pow_pos hC _) (pow_pos hB _) hv hLp A hA
    (fun i=>univ.pi (R i)) (fun i=>MeasurableSet.pi (Set.to_countable univ) (fun j _=>hR i j))
    hMassR hcapR hTailR hSign hδ
end
end R466

end

/-! ## R466.ActualPolydiscPacking -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
universe u

instance areaMeasure_sigmaFinite : SigmaFinite areaMeasure := by
  unfold areaMeasure
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : (0:ℝ)≤1/Real.pi)]
  rw [←ENNReal.smul_def]
  infer_instance

theorem majorize_finite_ennreal (A:ℝ≥0∞) (hA:A≠∞):A≤ENNReal.ofReal (A.toReal+1) := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),ENNReal.ofReal_toReal hA]
  exact le_self_add

theorem ratio_toReal_lt_one (x:ℝ≥0∞) (hx:x<1):x.toReal<1 := by
  have ht:x≠∞:=ne_of_lt (hx.trans ENNReal.one_lt_top)
  simpa using (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr hx

/-- Uniform genuine finite Hardy kernel packing from its signed Lq lower bound.
   All constants chosen before the finite family. -/
theorem hardy_uniform_kernel_packing (d:ℕ) (hd:0<d) {q c:ℝ} (hq:1<q) (hq2:q<2) (hc:0<c):
    ∃ N:ℕ,∃ P:ℝ,0<P ∧
      ∀ (ι:Type u) [Fintype ι] [Nonempty ι] (z:ι→Fin d→ℂ)
        (hz:∀ i j,‖z i j‖<1) (θ:ι→Fin d→Torus1)
        (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j)),
      c*(∑ i,∏ j,oneWeight (z i j))≤signAverage
        (fun ε=>∫ x,‖signedSynthesis (fun i=>hardyNormalizedKernel (z i) x) ε‖^q ∂Measure.pi (fun _:Fin d=>(volume:Measure Torus1))) →
      ENNReal.ofReal (∑ i,∏ j,oneWeight (z i j)) ≤ ENNReal.ofReal P*
        (Measure.pi (fun _:Fin d=>(volume:Measure Torus1))) (⋃ i,univ.pi (fun j=>closedBall (θ i j) ((2:ℝ)^N*(1-‖z i j‖)))):=by
  let C:ℝ:=(hardyC q).toReal+1
  let B:ℝ:=((ENNReal.ofReal 4)^q).toReal+1
  let ρE:ℝ≥0∞:=2*(2:ℝ≥0∞)^(-q)
  let ρ:ℝ:=ρE.toReal
  have hC:0<C:=by unfold C; positivity
  have hB:0<B:=by unfold B; positivity
  have hCE:hardyC q≤ENNReal.ofReal C:=majorize_finite_ennreal _ (hardyC_finite q hq)
  have hBE:(ENNReal.ofReal 4)^q≤ENNReal.ofReal B:=majorize_finite_ennreal _ (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
  have hρ:0≤ρ:=ENNReal.toReal_nonneg
  have hρ1:ρ<1:=ratio_toReal_lt_one _ (hardy_tail_ratio q hq)
  have hρE:ENNReal.ofReal ρ=ρE:=ENNReal.ofReal_toReal (ne_of_lt ((hardy_tail_ratio q hq).trans ENNReal.one_lt_top))
  obtain ⟨N,hN⟩:=choose_product_tail_index hq hq2 hc hC hρ hρ1 d
  let P:=B^d/((c*(C^d)^(-q/2))^(1/(1-q/2))-(d:ℝ)*C^d*ρ^N)
  have hP:0<P:=div_pos (pow_pos hB _) (sub_pos.mpr hN)
  refine ⟨N,P,hP,?_⟩
  intro ι inst1 inst2 z hz θ hθ hSign
  apply actual_product_sign_packing volume d hd (fun i=>hardyNormalizedKernel (z i))
    (fun i=>hardyNormalizedKernel_measurable (z i))
    (fun i j=>hardyKernelAmplitude q (z i j))
    (fun i j=>hardyKernelAmplitude_measurable q (z i j))
    (fun i j=>oneWeight (z i j)) (fun i j=>oneWeight_pos _ (hz i j))
    (fun i j=>closedBall (θ i j) ((2:ℝ)^N*(1-‖z i j‖))) (fun i j=>measurableSet_closedBall)
    hq hq2 hc hC hB hρ N (fun i x=>hardyKernel_product q (by linarith) (z i) x)
  · intro i j x
    exact (hardyAmplitude_cap q (by linarith) _ (hz i j) x).trans hBE
  · intro i j
    exact (hardy_one_mass q hq _ (hz i j)).trans (mul_le_mul_left hCE _)
  · intro i j
    have H:=hardy_one_tail q hq _ (hz i j) _ (hθ i j) N
    change _≤ENNReal.ofReal (C*ρ^N)*_
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_pow hρ,hρE]
    exact H.trans (mul_le_mul_left (mul_le_mul_left hCE _) _)
  · exact hSign
  · exact hN

/-- Uniform true normalized product Bergman kernel packing, using actual ambient
   area and zero extension from the open polydisc. -/
theorem bergman_uniform_kernel_packing (d:ℕ) (hd:0<d) {q c:ℝ} (hq:1<q) (hq2:q<2) (hc:0<c):
    ∃ N:ℕ,∃ P:ℝ,0<P ∧
      ∀ (ι:Type u) [Fintype ι] [Nonempty ι] (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<1),
      c*(∑ i,∏ j,(oneWeight (z i j))^2)≤signAverage
        (fun ε=>∫ x,‖signedSynthesis (fun i=>bergmanNormalizedKernel (z i) x) ε‖^q ∂Measure.pi (fun _:Fin d=>areaMeasure)) →
      ENNReal.ofReal (∑ i,∏ j,(oneWeight (z i j))^2) ≤ ENNReal.ofReal P*
        (Measure.pi (fun _:Fin d=>areaMeasure)) (⋃ i,univ.pi (fun j=>closedBall (z i j) ((2:ℝ)^N*(1-‖z i j‖)))):=by
  let C:ℝ:=(bergmanC q).toReal+1
  let B:ℝ:=((ENNReal.ofReal 4)^(2*q)).toReal+1
  let ρE:ℝ≥0∞:=4*(2:ℝ≥0∞)^(-(2*q))
  let ρ:ℝ:=ρE.toReal
  have hC:0<C:=by unfold C; positivity
  have hB:0<B:=by unfold B; positivity
  have hCE:bergmanC q≤ENNReal.ofReal C:=majorize_finite_ennreal _ (bergmanC_finite q hq)
  have hBE:(ENNReal.ofReal 4)^(2*q)≤ENNReal.ofReal B:=majorize_finite_ennreal _ (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
  have hρ:0≤ρ:=ENNReal.toReal_nonneg
  have hρ1:ρ<1:=ratio_toReal_lt_one _ (bergman_tail_ratio q hq)
  have hρE:ENNReal.ofReal ρ=ρE:=ENNReal.ofReal_toReal (ne_of_lt ((bergman_tail_ratio q hq).trans ENNReal.one_lt_top))
  obtain ⟨N,hN⟩:=choose_product_tail_index hq hq2 hc hC hρ hρ1 d
  let P:=B^d/((c*(C^d)^(-q/2))^(1/(1-q/2))-(d:ℝ)*C^d*ρ^N)
  have hP:0<P:=div_pos (pow_pos hB _) (sub_pos.mpr hN)
  refine ⟨N,P,hP,?_⟩
  intro ι inst1 inst2 z hz hSign
  apply actual_product_sign_packing areaMeasure d hd (fun i=>bergmanNormalizedKernel (z i))
    (fun i=>bergmanNormalizedKernel_measurable (z i))
    (fun i j=>bergmanKernelAmplitude q (z i j))
    (fun i j=>bergmanKernelAmplitude_measurable q (z i j))
    (fun i j=>(oneWeight (z i j))^2) (fun i j=>pow_pos (oneWeight_pos _ (hz i j)) _)
    (fun i j=>closedBall (z i j) ((2:ℝ)^N*(1-‖z i j‖))) (fun i j=>measurableSet_closedBall)
    hq hq2 hc hC hB hρ N (fun i x=>bergmanKernel_product q (by linarith) (z i) x)
  · intro i j x
    exact (bergmanAmplitude_cap q (by linarith) _ (hz i j) x).trans hBE
  · intro i j
    exact (bergman_one_mass q hq _ (hz i j)).trans (mul_le_mul_left hCE _)
  · intro i j
    have H:=bergman_one_tail q hq _ (hz i j) N
    change _≤ENNReal.ofReal (C*ρ^N)*_
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_pow hρ,hρE]
    exact H.trans (mul_le_mul_left (mul_le_mul_left hCE _) _)
  · exact hSign
  · exact hN
end
end R466

end

/-! ## R466.ActualProductMaximal -/

@[expose] public section
namespace R466
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
universe u v

variable {X:Type u} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {ι:Type v} [Countable ι]

theorem parametricBallMax_measurable (μ:Measure X) [SFinite μ] (c:ι→X) (r:ι→ℝ)
    {Y:Type u} [MeasurableSpace Y] (f:Y×X→ℝ≥0∞) (hf:Measurable f):
    Measurable (fun z:Y×X=>countableBallMax μ c r (fun t=>f (z.1,t)) z.2) := by
  unfold countableBallMax
  apply Measurable.iSup
  intro i
  have hA:Measurable (fun y:Y=>ballAverage μ (c i) (r i) (fun t=>f (y,t))):=
    (hf.lintegral_prod_right' (ν:=μ.restrict (closedBall (c i) (r i)))).div_const _
  have H: (fun z:Y×X=>(closedBall (c i) (r i)).indicator
      (fun _=>ballAverage μ (c i) (r i) (fun t=>f (z.1,t))) z.2)=
      (Prod.snd ⁻¹' closedBall (c i) (r i)).indicator
        (fun z:Y×X=>ballAverage μ (c i) (r i) (fun t=>f (z.1,t))) :=by
    funext z
    rfl
  rw [H]
  exact (hA.comp measurable_fst).indicator (measurable_snd measurableSet_closedBall)

/-- The actual iterated one-variable countable ball maximal operator on a finite product. -/
def productBallMax (μ:Measure X) (c:ι→X) (r:ι→ℝ) :
    (d:ℕ)→((Fin d→X)→ℝ≥0∞)→(Fin d→X)→ℝ≥0∞
  | 0,f,x=>f x
  | d+1,f,x=>countableBallMax μ c r
      (fun t=>productBallMax μ c r d (fun y=>f (Fin.cons t y)) (Fin.tail x)) (x 0)

theorem measurable_cons {n:ℕ}:Measurable (fun z:X×(Fin n→X)=>Fin.cons (α:=fun _:Fin (n+1)=>X) z.1 z.2):=by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero=>exact measurable_fst
  | succ j=>exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_tail {n:ℕ}:Measurable (Fin.tail:(Fin (n+1)→X)→(Fin n→X)):=by
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply i.succ

theorem productBallMax_measurable_param (μ:Measure X) [SFinite μ] (c:ι→X) (r:ι→ℝ):
    ∀ (d:ℕ) (Y:Type u) [MeasurableSpace Y] (f:Y×(Fin d→X)→ℝ≥0∞), Measurable f→
      Measurable (fun z:Y×(Fin d→X)=>productBallMax μ c r d (fun x=>f (z.1,x)) z.2) := by
  intro d
  induction d with
  | zero=>
    intro Y iY f hf
    simpa [productBallMax] using hf
  | succ n ih=>
    intro Y iY f hf
    let f1:(Y×X)×(Fin n→X)→ℝ≥0∞:=fun z=>f (z.1.1,Fin.cons z.1.2 z.2)
    have hf1:Measurable f1:=hf.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_cons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hM:=ih (Y×X) f1 hf1
    let g:(Y×(Fin n→X))×X→ℝ≥0∞:=fun z=>
      productBallMax μ c r n (fun y=>f (z.1.1,Fin.cons z.2 y)) z.1.2
    have hg:Measurable g:=hM.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
    have hMg:=parametricBallMax_measurable μ c r g hg
    have H:Measurable (fun z:Y×(Fin (n+1)→X)=>
      (((z.1,Fin.tail z.2),z.2 0): (Y×(Fin n→X))×X)):=
      (measurable_fst.prodMk (measurable_tail.comp measurable_snd)).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
    exact hMg.comp H

theorem productBallMax_measurable (μ:Measure X) [SFinite μ] (c:ι→X) (r:ι→ℝ)
    (d:ℕ) (f:(Fin d→X)→ℝ≥0∞) (hf:Measurable f):
    Measurable (productBallMax μ c r d f) := by
  let F:PUnit.{u+1}×(Fin d→X)→ℝ≥0∞:=fun z=>f z.2
  have hF:Measurable F:=hf.comp measurable_snd
  exact (productBallMax_measurable_param μ c r d _ F hF).comp (measurable_prodMk_left (x:=PUnit.unit))

theorem productBallMax_bound (μ:Measure X) (c:ι→X) (r:ι→ℝ)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    (d:ℕ) (f:(Fin d→X)→ℝ≥0∞) (K:ℝ≥0∞) (hf:∀ x,f x≤K):
    ∀ x,productBallMax μ c r d f x≤K := by
  induction d with
  | zero=>simpa [productBallMax] using hf
  | succ n ih=>
    intro x
    rw [productBallMax]
    exact countableBallMax_bound μ c r hμ0 hμt _ K
      (fun t=>ih (fun y=>f (Fin.cons t y)) (fun y=>hf _) (Fin.tail x)) (x 0)

theorem lintegral_product_split {n:ℕ} (μs:Fin (n+1)→Measure X) [∀ i,SigmaFinite (μs i)]
    (f:(Fin (n+1)→X)→ℝ≥0∞) (hf:Measurable f):
    (∫⁻ x,f x ∂Measure.pi μs) =
      ∫⁻ a, (∫⁻ y:Fin n→X,f (Fin.cons a y) ∂Measure.pi (fun i=>μs i.succ)) ∂μs 0 := by
  have H:=((measurePreserving_piFinSuccAbove μs 0).symm).lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>X) 0).symm.measurableEmbedding f
  rw [←H]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
  exact lintegral_prod _ (hf.comp measurable_cons).aemeasurable

theorem lintegral_product_split_reverse {n:ℕ} (μ:Measure X) [SigmaFinite μ]
    (f:(Fin (n+1)→X)→ℝ≥0∞) (hf:Measurable f):
    (∫⁻ x,f x ∂Measure.pi (fun _=>μ)) =
      ∫⁻ y:Fin n→X,(∫⁻ a,f (Fin.cons a y) ∂μ) ∂Measure.pi (fun _=>μ):=by
  rw [lintegral_product_split (fun _=>μ) f hf]
  exact lintegral_lintegral_swap (hf.comp measurable_cons).aemeasurable

/-- True all-dimensional strong bound for the iterated product maximal of bounded functions. -/
theorem productBallMax_strong_bounded (μ:Measure X) [SigmaFinite μ] (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (c:ι→X) (r:ι→ℝ) (hr:∀ i,0≤r i)
    (hμ0:∀ i,μ (closedBall (c i) (r i))≠0) (hμt:∀ i,μ (closedBall (c i) (r i))≠∞)
    {p:ℝ} (hp:1<p) (d:ℕ)
    (f:(Fin d→X)→ℝ≥0∞) (hf:Measurable f) (K:ℝ≥0∞) (hK:K≠∞) (hfK:∀ x,f x≤K):
    (∫⁻ x,(productBallMax μ c r d f x)^p ∂Measure.pi (fun _=>μ)) ≤
      (ENNReal.ofReal (2^p)*(ENNReal.ofReal p*C)/ENNReal.ofReal (p-1))^d*
        (∫⁻ x,(f x)^p ∂Measure.pi (fun _=>μ)):=by
  let A:=ENNReal.ofReal (2^p)*(ENNReal.ofReal p*C)/ENNReal.ofReal (p-1)
  induction d with
  | zero=>simp [productBallMax]
  | succ n ih=>
    change _≤A^(n+1)*_
    let g:(Fin (n+1)→X)→ℝ≥0∞:=fun x=>productBallMax μ c r n
      (fun y=>f (Fin.cons (x 0) y)) (Fin.tail x)
    have hg:Measurable g:=by
      have H:=productBallMax_measurable_param μ c r n X (fun z=>f (Fin.cons z.1 z.2)) (hf.comp measurable_cons)
      exact H.comp (((measurable_pi_apply 0).prodMk measurable_tail))
    have hgK:∀ x,g x≤K:=fun x=>productBallMax_bound μ c r hμ0 hμt n _ _ (fun y=>hfK _) _
    have hm:=productBallMax_measurable μ c r (n+1) f hf
    have hsplit:=lintegral_product_split_reverse μ (fun x=>(productBallMax μ c r (n+1) f x)^p) (hm.pow_const _)
    rw [hsplit]
    have hOne:∀ y:Fin n→X,
      (∫⁻ t,(productBallMax μ c r (n+1) f (Fin.cons t y))^p ∂μ)≤
      A*(∫⁻ t,(g (Fin.cons t y))^p ∂μ):=by
      intro y
      have hgy:Measurable (fun t=>g (Fin.cons t y)):=hg.comp (measurable_cons.comp measurable_prodMk_right)
      have H:=countableBallMax_strong_bounded μ C hC c r hr hμ0 hμt _ hgy K hK (fun t=>hgK _) hp
      simp only [productBallMax,Fin.cons_zero,Fin.tail_cons] 
      unfold g at H
      simp only [Fin.cons_zero,Fin.tail_cons] at H
      unfold A
      simp only [div_eq_mul_inv] at H ⊢
      exact H.trans_eq (by ac_rfl)
    calc
      _≤∫⁻ y:Fin n→X,A*(∫⁻ t,(g (Fin.cons t y))^p ∂μ) ∂Measure.pi (fun _=>μ):=lintegral_mono hOne
      _=A*(∫⁻ x,g x^p ∂Measure.pi (fun _:Fin (n+1)=>μ)):=by
        rw [lintegral_product_split_reverse μ _ (hg.pow_const p)]
        exact lintegral_const_mul A (((hg.pow_const p).comp measurable_cons).lintegral_prod_left' (μ:=μ))
      _=A*(∫⁻ t,(∫⁻ y:Fin n→X,(g (Fin.cons t y))^p ∂Measure.pi (fun _=>μ)) ∂μ):=by
        rw [lintegral_product_split (fun _=>μ) _ (hg.pow_const p)]
      _≤A*(∫⁻ t,A^n*(∫⁻ y:Fin n→X,(f (Fin.cons t y))^p ∂Measure.pi (fun _=>μ)) ∂μ):=by
        apply mul_le_mul_right
        apply lintegral_mono
        intro t
        unfold g
        simp only [Fin.cons_zero,Fin.tail_cons]
        exact ih _ (hf.comp (measurable_cons.comp measurable_prodMk_left)) (fun y=>hfK _)
      _=_:=by
        have hFn:Measurable (fun t:X=>(∫⁻ y:Fin n→X,(f (Fin.cons t y))^p ∂Measure.pi (fun _=>μ))):=
          ((hf.pow_const p).comp measurable_cons).lintegral_prod_right'
        rw [lintegral_const_mul (A^n) hFn]
        rw [←lintegral_product_split (fun _=>μ) _ (hf.pow_const p),pow_succ']
        ac_rfl
end
end R466

end

/-! ## R466.ActualRectangleMaximal -/

@[expose] public section
namespace R466
open Set MeasureTheory Metric Filter TopologicalSpace
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
universe u

variable {X:Type u} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [SeparableSpace X] [Nonempty X]

abbrev BallIndex:=ℕ×{a:ℚ//0<a}
def denseBallCenter (a:BallIndex):X:=denseSeq X a.1
def denseBallRadius (a:BallIndex):ℝ:=(a.2.val:ℝ)
theorem denseBallRadius_pos (a:BallIndex):0<denseBallRadius a:=by unfold denseBallRadius;exact_mod_cast a.2.2

theorem denseBall_contains (x:X) {r:ℝ} (hr:0<r):
    ∃ a:BallIndex,closedBall x r⊆closedBall (denseBallCenter a:X) (denseBallRadius a) ∧
         closedBall (denseBallCenter a:X) (denseBallRadius a)⊆closedBall x (4*(4*r)) :=by
  obtain ⟨k,hk⟩:=(denseRange_denseSeq X).exists_dist_lt x hr
  obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (by linarith : 2*r<4*r)
  have hq:0<q:=by exact_mod_cast (show (0:ℝ)<(q:ℝ) from by linarith)
  let a:BallIndex:=(k,⟨q,hq⟩)
  refine ⟨a,?_,?_⟩
  · intro y hy
    change dist y (denseSeq X k)≤(q:ℝ)
    have H:=dist_triangle y x (denseSeq X k)
    change dist y x≤r at hy
    linarith
  · intro y hy
    have H:=dist_triangle y (denseSeq X k) x
    change dist y (denseSeq X k)≤(q:ℝ) at hy
    change dist y x≤4*(4*r)
    rw [dist_comm (denseSeq X k) x] at H
    linarith

/-- Positive-radius balls, without restricting the centre or the radius, are
dominated by actual countable balls with at most two doubling losses. -/
theorem arbitrary_ball_integral_bound (μ:Measure X) (D:ℝ≥0∞)
    (hD:∀ x r,0≤r→μ (closedBall x (4*r))≤D*μ (closedBall x r))
    (hμ0:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠0)
    (hμt:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠∞)
    (f:X→ℝ≥0∞) (x y:X) (r:ℝ) (hr:0<r) (hy:y∈closedBall x r):
    (∫⁻ t in closedBall x r,f t ∂μ)≤
      ((D^2)*μ (closedBall x r))*countableBallMax μ (denseBallCenter (X:=X)) denseBallRadius f y :=by
  obtain ⟨a,ha,hb⟩:=denseBall_contains x hr
  let Q:=closedBall (denseBallCenter a:X) (denseBallRadius a)
  have h0:μ Q≠0:=hμ0 _ _ (denseBallRadius_pos a)
  have ht:μ Q≠∞:=hμt _ _ (denseBallRadius_pos a)
  have hVol:μ Q≤D^2*μ (closedBall x r):=by
    calc
      _≤μ (closedBall x (4*(4*r))):=measure_mono hb
      _≤D*μ (closedBall x (4*r)):=hD _ _ (by positivity)
      _≤D*(D*μ (closedBall x r)):=mul_le_mul_right (hD _ _ hr.le) _
      _=_:=by rw [pow_two,mul_assoc]
  have hmax:ballAverage μ (denseBallCenter a) (denseBallRadius a) f≤
      countableBallMax μ (denseBallCenter (X:=X)) denseBallRadius f y:=by
    apply le_iSup_of_le a
    rw [indicator_of_mem (ha hy)]
  calc
    _≤∫⁻ t in Q,f t ∂μ:=lintegral_mono' (Measure.restrict_mono ha le_rfl) le_rfl
    _=μ Q*ballAverage μ (denseBallCenter a) (denseBallRadius a) f:=by
      unfold ballAverage
      exact (ENNReal.mul_div_cancel h0 ht).symm
    _≤_:=mul_le_mul' hVol hmax

/-- Actual arbitrary products of positive-radius balls: original rectangle
integrals dominated by the iterated countable maximal. -/
theorem arbitrary_rectangle_integral_bound (μ:Measure X) [SigmaFinite μ] (D:ℝ≥0∞)
    (hD:∀ x r,0≤r→μ (closedBall x (4*r))≤D*μ (closedBall x r))
    (hμ0:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠0)
    (hμt:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠∞)
    (d:ℕ) (f:(Fin d→X)→ℝ≥0∞) (hf:Measurable f)
    (c:Fin d→X) (r:Fin d→ℝ) (hr:∀ j,0<r j) (y:Fin d→X) (hy:∀ j,y j∈closedBall (c j) (r j)):
    (∫⁻ x in univ.pi (fun j=>closedBall (c j) (r j)),f x ∂Measure.pi (fun _=>μ))≤
      (D^2)^d*(∏ j,μ (closedBall (c j) (r j)))*
         productBallMax μ (denseBallCenter (X:=X)) denseBallRadius d f y:=by
  induction d with
  | zero=>
    have hU:(univ.pi (fun j:Fin 0=>closedBall (c j) (r j)))=univ:=by ext x;simp
    rw [hU,Measure.restrict_univ]
    simp only [pow_zero,Finset.univ_eq_empty,Finset.prod_empty,mul_one,one_mul,productBallMax]
    have H:∀ x:Fin 0→X,f x=f y:=fun x=>congrArg f (Subsingleton.elim _ _)
    simp only [H,lintegral_const,Measure.pi_empty_univ,mul_one]
    exact le_rfl
  | succ n ih=>
    rw [Measure.restrict_pi_pi]
    rw [lintegral_product_split (fun j=>μ.restrict (closedBall (c j) (r j))) f hf]
    let g:X→ℝ≥0∞:=fun t=>productBallMax μ (denseBallCenter (X:=X)) denseBallRadius n
      (fun x=>f (Fin.cons t x)) (Fin.tail y)
    have hg:Measurable g:=
      (productBallMax_measurable_param μ denseBallCenter denseBallRadius n X (fun z=>f (Fin.cons z.1 z.2))
        (hf.comp measurable_cons)).comp measurable_prodMk_right
    let A:ℝ≥0∞:=(D^2)^n*(∏ j:Fin n,μ (closedBall (c j.succ) (r j.succ)))
    calc
      _≤∫⁻ t in closedBall (c 0) (r 0),A*g t ∂μ:=by
        apply lintegral_mono
        intro t
        have H:=ih (fun x=>f (Fin.cons t x)) (hf.comp (measurable_cons.comp measurable_prodMk_left))
          (fun j=>c j.succ) (fun j=>r j.succ) (fun j=>hr j.succ) (Fin.tail y) (fun j=>hy j.succ)
        rw [Measure.restrict_pi_pi] at H
        exact H
      _=A*(∫⁻ t in closedBall (c 0) (r 0),g t ∂μ):=lintegral_const_mul A hg
      _≤A*(((D^2)*μ (closedBall (c 0) (r 0)))*countableBallMax μ denseBallCenter denseBallRadius g (y 0)):=
        mul_le_mul_right (arbitrary_ball_integral_bound μ D hD hμ0 hμt g _ _ _ (hr 0) (hy 0)) _
      _=_:=by
        unfold A
        rw [Fin.prod_univ_succ,pow_succ (D^2) n,productBallMax]
        unfold g
        ac_rfl

theorem arbitrary_rectangle_average_bound (μ:Measure X) [SigmaFinite μ] (D:ℝ≥0∞)
    (hD:∀ x r,0≤r→μ (closedBall x (4*r))≤D*μ (closedBall x r))
    (hμ0:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠0)
    (hμt:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠∞)
    (d:ℕ) (f:(Fin d→X)→ℝ≥0∞) (hf:Measurable f)
    (c:Fin d→X) (r:Fin d→ℝ) (hr:∀ j,0<r j) (y:Fin d→X) (hy:∀ j,y j∈closedBall (c j) (r j)):
    (∫⁻ x in univ.pi (fun j=>closedBall (c j) (r j)),f x ∂Measure.pi (fun _=>μ))/
        (Measure.pi (fun _:Fin d=>μ)) (univ.pi (fun j=>closedBall (c j) (r j))) ≤
      (D^2)^d*productBallMax μ (denseBallCenter (X:=X)) denseBallRadius d f y:=by
  rw [Measure.pi_pi]
  have h0:(∏ j,μ (closedBall (c j) (r j)))≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>hμ0 _ _ (hr j))
  have ht:(∏ j,μ (closedBall (c j) (r j)))≠∞:=ENNReal.prod_ne_top (fun j _=>hμt _ _ (hr j))
  apply (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ht)).mpr
  exact (arbitrary_rectangle_integral_bound μ D hD hμ0 hμt d f hf c r hr y hy).trans_eq (by ac_rfl)
end
end R466

end
