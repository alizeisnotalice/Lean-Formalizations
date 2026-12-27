module

public import R324.ActualComplexDualLp
public import Directional.ActualSelectionSeparation
public import R324.ActualAngularAtomCosts
public import Directional.ActualSchwartzDensityReceiver
public import R324.FiniteDisjointPath
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Directional.AnnularCombineRegional

/-! ## Directional.GenericLpDual -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Complex Finset Metric R324
open scoped ENNReal NNReal Topology Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000
variable {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
    [MeasureSpace V][BorelSpace V][IsFiniteMeasureOnCompacts (volume:Measure V)]
variable {I:Type*}[Fintype I]

def genericVectorSq (f:I→V→ℝ≥0∞)(x:V):ℝ≥0∞:=∑i,(f i x)^2
lemma genericVectorSq_measurable {f:I→V→ℝ≥0∞}(hf:∀i,Measurable (f i)):Measurable (genericVectorSq f):=
  Finset.measurable_sum _ (fun i _=>(hf i).pow_const (2:ℕ))

theorem generic_positive_dual_moment {F:V→ℝ≥0∞}(hmF:Measurable F){B:ℝ≥0∞}
    (hB:B≠⊤)(hFb:∀x,F x≤ B){r:ℝ}(hr:1<r)(D:ℝ≥0∞)
    (hTest:∀(h:V→ℝ),Measurable h→Integrable h volume→(∀x,0≤ h x)→(∃M:ℝ,∀x,h x≤ M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤ D*(∫⁻x,ENNReal.ofReal ((h x)^(r/(r-1))))^(1/(r/(r-1)))):
    (∫⁻x,(F x)^r)≤ D^r:=by
  let s:=r/(r-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  let U:=fun n:ℕ=>Metric.ball (0:V) (n+1:ℝ)
  let f:=fun x=>(F x).toReal
  have hf:Measurable f:=hmF.ennreal_toReal
  have hf0:∀x,0≤ f x:=fun _=>ENNReal.toReal_nonneg
  have hfB:∀x,f x≤ B.toReal:=fun x=>ENNReal.toReal_mono hB (hFb x)
  have hFin:∀x,F x≠⊤:=fun x=>ne_top_of_le_ne_top hB (hFb x)
  have hAux:∀n,(∫⁻x in U n,(F x)^r)≤ D^r:=by
    intro n
    let h:V→ℝ:=(U n).indicator (fun x=>f x^(r-1))
    have hm:Measurable h:=(hf.pow_const (r-1)).indicator measurableSet_ball
    have hn:∀x,0≤ h x:=fun x=>by
      by_cases hx:x∈U n
      · rw [show h x=f x^(r-1) from indicator_of_mem hx _];positivity
      · rw [show h x=0 from indicator_of_notMem hx _]
    have hM:∀x,h x≤ B.toReal^(r-1):=by
      intro x
      by_cases hx:x∈U n
      · rw [show h x=f x^(r-1) from indicator_of_mem hx _];exact Real.rpow_le_rpow (hf0 x) (hfB x) (by linarith)
      · rw [show h x=0 from indicator_of_notMem hx _];positivity
    have hi:Integrable h volume:=by
      apply (integrable_indicator_iff measurableSet_ball).2
      letI : IsFiniteMeasure (volume.restrict (U n)):=⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
      apply (integrable_const (B.toReal^(r-1))).mono' (hf.pow_const (r-1)).aestronglyMeasurable
      exact Eventually.of_forall fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _)]
        exact Real.rpow_le_rpow (hf0 x) (hfB x) (by linarith)
    let L:=∫⁻x in U n,(F x)^r
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=B^r*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB) measure_ball_lt_top.ne
      · unfold L
        refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hFb x) (by linarith:0≤ r))).trans_eq ?_
        rw [lintegral_const,Measure.restrict_apply_univ]
    have hE1:(∫⁻x,F x*ENNReal.ofReal (h x))=L:=by
      have he:∀x,F x*ENNReal.ofReal (h x)=(U n).indicator (fun x=>(F x)^r) x:=by
        intro x
        by_cases hx:x∈U n
        · rw [show h x=f x^(r-1) from indicator_of_mem hx _,indicator_of_mem hx,
            ←ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by linarith),show ENNReal.ofReal (f x)=F x from ENNReal.ofReal_toReal (hFin x)]
          have heq:(F x)*(F x)^(r-1)=(F x)^r:=by
            calc
              _=(F x)^(1:ℝ)*(F x)^(r-1):=by rw [ENNReal.rpow_one]
              _=(F x)^(1+(r-1)):=(ENNReal.rpow_add_of_nonneg 1 (r-1) (by norm_num) (by linarith)).symm
              _=_:=by congr 1;ring
          simpa using heq
        · rw [show h x=0 from indicator_of_notMem hx _,indicator_of_notMem hx,ENNReal.ofReal_zero,mul_zero]
      simp_rw [he]
      exact lintegral_indicator measurableSet_ball _
    have hE2:(∫⁻x,ENNReal.ofReal ((h x)^s))=L:=by
      have he:∀x,ENNReal.ofReal ((h x)^s)=(U n).indicator (fun x=>(F x)^r) x:=by
        intro x
        by_cases hx:x∈U n
        · rw [show h x=f x^(r-1) from indicator_of_mem hx _,indicator_of_mem hx,←Real.rpow_mul (hf0 x),
            show (r-1)*s=r by unfold s;field_simp [show r-1≠0 by linarith],
            ←ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by linarith),show ENNReal.ofReal (f x)=F x from ENNReal.ofReal_toReal (hFin x)]
        · rw [show h x=0 from indicator_of_notMem hx _,indicator_of_notMem hx,Real.zero_rpow hs.ne',ENNReal.ofReal_zero]
      simp_rw [he]
      exact lintegral_indicator measurableSet_ball _
    have hP:=hTest h hm hi hn ⟨_,hM⟩
    rw [hE1,show (r/(r-1))=s from rfl,hE2] at hP
    exact ennreal_power_dual_absorb hr hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let W:=fun n:ℕ=>(U n).indicator (fun x=>(F x)^r)
  have hmV:∀n,Measurable (W n):=fun n=>(hmF.pow_const r).indicator measurableSet_ball
  have hMv:Monotone W:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [W,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [W,indicator_of_notMem hx];exact bot_le
  have he:∀x,(F x)^r=⨆n,W n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:V))
      have hx:x∈U n:=by change dist x (0:V)<(n:ℝ)+1;linarith
      exact (show (F x)^r=W n x by unfold W;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>W k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [W,hx]
  simp_rw [he]
  rw [lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold W
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n
lemma genericVectorSq_cauchy (f g:I→V→ℝ≥0∞)(x:V):
    (∑i,f i x*g i x)≤(genericVectorSq f x)^(1/2:ℝ)*(genericVectorSq g x)^(1/2:ℝ):=by
  letI:MeasurableSpace I:=⊤
  letI:MeasurableSingletonClass I:=⟨fun _=>by trivial⟩
  have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count:Measure I) Real.HolderConjugate.two_two
    (f:=fun i=>f i x) (g:=fun i=>g i x) (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [Pi.mul_apply,lintegral_count,tsum_fintype] at h
  simpa only [genericVectorSq,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h

lemma genericVectorSq_le_bound {f:I→V→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀i x,f i x≤ B)(x:V):
    genericVectorSq f x≤(Fintype.card I:ℝ≥0∞)*B^2:=by
  unfold genericVectorSq
  exact (Finset.sum_le_sum (fun i _=>pow_le_pow_left' (hB i x) 2)).trans_eq (by simp [nsmul_eq_mul])
lemma genericVectorSq_coord_bound (f:I→V→ℝ≥0∞)(x:V)(i:I):
    f i x≤(genericVectorSq f x)^(1/2:ℝ):=by
  have h:(f i x)^2≤ genericVectorSq f x:=Finset.single_le_sum (f:=fun j=>(f j x)^2) (fun _ _=>bot_le) (Finset.mem_univ i)
  have hh:=ENNReal.rpow_le_rpow h (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one] at hh
  exact hh
lemma genericVectorSq_zero {f:I→V→ℝ≥0∞}{x:V}(h:genericVectorSq f x=0)(i:I):f i x=0:=by
  have hh:=genericVectorSq_coord_bound f x i
  rw [h,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] at hh
  exact le_antisymm hh bot_le
lemma generic_ennreal_rpow_add_nonzero {a:ℝ≥0∞}(ha:a≠0)(ht:a≠⊤)(u v:ℝ):
    a^u*a^v=a^(u+v):=(ENNReal.rpow_add _ _ ha ht).symm

/-- Positive finite vector ℓ² duality on the actual Euclidean space,
using explicit bounded measurable norming tests on exhausting balls. -/
theorem generic_positive_vector_dual {f:I→V→ℝ≥0∞}(hmf:∀i,Measurable (f i))
    {B:ℝ≥0∞}(hBt:B≠⊤)(hB:∀i x,f i x≤ B){p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀(g:I→V→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤ A)→
      (∫⁻x,∑i,f i x*g i x)≤ D*(∫⁻x,(genericVectorSq g x)^(p/(p-1)/2))^(1/(p/(p-1)))):
    (∫⁻x,(genericVectorSq f x)^(p/2))≤ D^p:=by
  let s:=p/(p-1)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let S:=genericVectorSq f
  let E:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*B^2
  have hEt:E≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hBt)
  have hSE:∀x,S x≤ E:=genericVectorSq_le_bound hB
  have hmS:Measurable S:=genericVectorSq_measurable hmf
  have hSt:∀x,S x≠⊤:=fun x=>ne_top_of_le_ne_top hEt (hSE x)
  let U:=fun n:ℕ=>Metric.ball (0:V) (n+1:ℝ)
  have hAux:∀n,(∫⁻x in U n,(S x)^(p/2))≤ D^p:=by
    intro n
    let g:I→V→ℝ≥0∞:=fun i x=>if x∈U n∧S x≠0 then f i x*(S x)^(p/2-1) else 0
    have hmG:∀i,Measurable (g i):=fun i=>
      Measurable.ite (MeasurableSet.inter measurableSet_ball (hmS (measurableSet_singleton (0:ℝ≥0∞)) |>.compl))
        ((hmf i).mul (hmS.pow_const (p/2-1))) measurable_const
    have hGb:∀i x,g i x≤ E^((p-1)/2):=by
      intro i x
      unfold g
      split_ifs with hx
      · refine (mul_le_mul_left (genericVectorSq_coord_bound f x i) _).trans ?_
        rw [generic_ennreal_rpow_add_nonzero hx.2 (hSt x),show 1/2+(p/2-1)=(p-1)/2 by ring]
        exact ENNReal.rpow_le_rpow (hSE x) (by linarith)
      · exact bot_le
    let L:=∫⁻x in U n,(S x)^(p/2)
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=E^(p/2)*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEt) measure_ball_lt_top.ne
      · unfold L
        exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hSE x) (by positivity:p/2≥0))).trans_eq
          (by rw [lintegral_const,Measure.restrict_apply_univ])
    have hEq1:∀x,(∑i,f i x*g i x)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith)]
        · have he:∀i,f i x*g i x=(f i x)^2*(S x)^(p/2-1):=by
            intro i;unfold g;rw [if_pos ⟨hx,hz⟩];ring
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          calc
            _=(S x)^(1:ℝ)*(S x)^(p/2-1):=by rw [ENNReal.rpow_one]
            _=_:=by rw [generic_ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
      · simp [g,hx]
    have hEq2:∀x,(genericVectorSq g x)^(s/2)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [genericVectorSq,g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith),
            ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
        · have he:∀i,(g i x)^2=(f i x)^2*(S x)^(p-2):=by
            intro i
            unfold g
            have hP:((S x)^(p/2-1))^2=(S x)^(p-2):=by
              rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
              congr 1
              norm_num
              ring
            rw [if_pos ⟨hx,hz⟩,mul_pow,hP]
          unfold genericVectorSq
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          have hPow:S x*(S x)^(p-2)=(S x)^(p-1):=by
            calc
              _=(S x)^(1:ℝ)*(S x)^(p-2):=by rw [ENNReal.rpow_one]
              _=_:=by rw [generic_ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
          rw [hPow,←ENNReal.rpow_mul,show (p-1)*(s/2)=p/2 by unfold s;field_simp [show p-1≠0 by linarith] <;> ring]
      · simp [g,hx,genericVectorSq,ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
    have hP:=hTest g hmG ⟨E^((p-1)/2),ENNReal.rpow_ne_top_of_nonneg (by linarith) hEt,hGb⟩
    change (∫⁻x,∑i,f i x*g i x)≤ D*(∫⁻x,(genericVectorSq g x)^(s/2))^(1/s) at hP
    simp_rw [hEq1,hEq2] at hP
    have hMe:MeasurableSet (U n):=measurableSet_ball
    simp_rw [lintegral_indicator hMe] at hP
    change L≤ D*L^(1/s) at hP
    exact ennreal_power_dual_absorb hp hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let W:=fun n:ℕ=>(U n).indicator (fun x=>(S x)^(p/2))
  have hmV:∀n,Measurable (W n):=fun n=>(hmS.pow_const (p/2)).indicator measurableSet_ball
  have hMv:Monotone W:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [W,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [W,indicator_of_notMem hx];exact bot_le
  have he:∀x,(S x)^(p/2)=⨆n,W n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:V))
      have hx:x∈U n:=by change dist x (0:V)<(n:ℝ)+1;linarith
      exact (show (S x)^(p/2)=W n x by unfold W;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>W k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [W,hx]
  change (∫⁻x,(S x)^(p/2))≤_
  simp_rw [he,lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold W
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n
theorem generic_complex_scalar_dual {F:V→ℂ}(hmF:Measurable F){M:ℝ}(hMF:∀x,‖F x‖≤ M)
    {p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀g:V→ℂ,BoundedData volume g→ENNReal.ofReal ‖∫x,F x*conj (g x)‖≤
      D*(∫⁻x,ENNReal.ofReal (‖g x‖^(p/(p-1))))^(1/(p/(p-1)))):
    (∫⁻x,ENNReal.ofReal (‖F x‖^p))≤ D^p:=by
  have hM:0≤ M:=(norm_nonneg (F 0)).trans (hMF 0)
  have h:=generic_positive_dual_moment (F:=fun x=>ENNReal.ofReal ‖F x‖) hmF.norm.ennreal_ofReal
    (B:=ENNReal.ofReal M) ENNReal.ofReal_ne_top (fun x=>ENNReal.ofReal_le_ofReal (hMF x)) hp D
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤ p)]
  apply h
  intro u hmu hiu hu hBu
  let s:=p/(p-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  obtain ⟨N,hN⟩:=hBu
  have hN0:0≤ N:=(hu 0).trans (hN 0)
  let g:V→ℂ:=fun x=>complexNormPhase (F x)*(u x:ℂ)
  have hmg:Measurable g:=(complexNormPhase_measurable.comp hmF).mul (Complex.continuous_ofReal.measurable.comp hmu)
  have hgB:∀x,‖g x‖≤ u x:=by
    intro x
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu x)]
    exact (mul_le_mul_of_nonneg_right (complexNormPhase_norm_le _) (hu x)).trans_eq (one_mul _)
  have hig:Integrable g:=hiu.mono' hmg.aestronglyMeasurable (Eventually.of_forall hgB)
  have hG:=hTest g ⟨hmg,hig,N,hN0,fun x=>(hgB x).trans (hN x)⟩
  have hEq:∀x,F x*conj (g x)=(‖F x‖*u x:ℝ):=fun x=>complexNorming_pair _ (hu x)
  have hI:Integrable (fun x=>‖F x‖*u x):=by
    apply (hiu.const_mul M).mono' (hmF.norm.mul hmu).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      change ‖‖F x‖*u x‖ ≤ M*u x
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hu x))]
      exact mul_le_mul_of_nonneg_right (hMF x) (hu x)
  simp_rw [hEq] at hG
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x=>mul_nonneg (norm_nonneg _) (hu x)),
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>mul_nonneg (norm_nonneg _) (hu x))] at hG
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _)] at hG
  refine hG.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (hgB x) hs.le))) (by positivity:0≤1/s)) _)
end
end Directional

end

/-! ## Directional.PositiveKernelVector -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
    [MeasureSpace V][BorelSpace V][IsFiniteMeasureOnCompacts (volume:Measure V)]
variable {I:Type*}[Fintype I]

/-- Receiver for concrete symmetric positive probability convolutions.
All fields below are literal averaging, pairing and scalar-max bounds;
there is no vector multiplier or target-energy field. -/
structure PositiveKernelFamily (I V:Type*)[Fintype I][MeasurableSpace V][MeasureSpace V] where
  T:I → (V → ℝ≥0∞) → V → ℝ≥0∞
  M:(V → ℝ≥0∞) → V → ℝ≥0∞
  C:ℝ → ℝ≥0∞
  measurable_T:∀i {f},Measurable f → Measurable (T i f)
  measurable_M:∀{f},Measurable f → Measurable (M f)
  bounded_T:∀i {f}{b:ℝ≥0∞},(∀x,f x ≤ b) → ∀x,T i f x ≤ b
  square_T:∀i {f},Measurable f → ∀x,(T i f x)^2 ≤ T i (fun x=> (f x)^2) x
  T_pair:∀i {f g},Measurable f → Measurable g → (∫⁻x,T i f x*g x)=(∫⁻x,f x*T i g x)
  T_le_M:∀i {f},Measurable f → ∀x,T i f x ≤ M f x
  strong_M:∀{r:ℝ},1 < r → ∀{f},Measurable f → (∫⁻x,(M f x)^r) ≤ C r*(∫⁻x,(f x)^r)
  finite_C:∀{r:ℝ},1 < r → C r≠⊤

namespace PositiveKernelFamily
variable (P:PositiveKernelFamily I V)

lemma weightedPayment (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){h:V → ℝ}(hm:Measurable h):
    (∫⁻x,genericVectorSq (fun i=> P.T i (f i)) x*ENNReal.ofReal (h x)) ≤ 
      ∫⁻x,genericVectorSq f x*P.M (fun x=> ENNReal.ofReal (h x)) x:=by
  let H:=fun x=> ENNReal.ofReal (h x)
  let M:=P.M H
  have hmH:Measurable H:=hm.ennreal_ofReal
  have hmM:Measurable M:=P.measurable_M hmH
  have hmT:∀i,Measurable (P.T i (f i)):=fun i=> P.measurable_T i (hf i)
  have hPay:∀i,(∫⁻x,(P.T i (f i) x)^2*H x) ≤ ∫⁻x,(f i x)^2*M x:=by
    intro i
    refine (lintegral_mono (fun x=> mul_le_mul_left (P.square_T i (hf i) x) _)).trans ?_
    rw [P.T_pair i ((hf i).pow_const (2:ℕ)) hmH]
    exact lintegral_mono fun x=> mul_le_mul_right (P.T_le_M i hmH x) _
  unfold genericVectorSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum (f:=fun i x=>P.T i (f i) x^2*H x) _ (fun i _=> ((hmT i).pow_const (2:ℕ)).mul hmH),
    lintegral_finsetSum (f:=fun i x=>f i x^2*M x) _ (fun i _=> ((hf i).pow_const (2:ℕ)).mul hmM)]
  exact Finset.sum_le_sum (fun i _=> hPay i)

theorem vectorAboveTwo (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){B:ℝ≥0∞}
    (hB:∀i x,f i x ≤ B)(hBt:B≠⊤){q:ℝ}(hq:1 < q):
    (∫⁻x,(genericVectorSq (fun i=> P.T i (f i)) x)^q) ≤ 
      (P.C (q/(q-1)))^(q-1)*(∫⁻x,(genericVectorSq f x)^q):=by
  let s:=q/(q-1)
  let C:ℝ≥0∞:=(P.C s)^(1/s)
  let G:=genericVectorSq f
  let T:=fun i=> P.T i (f i)
  let F:=genericVectorSq T
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1 < s:=(lt_div_iff₀ (by linarith:0 < q-1)).2 (by linarith)
  have hmT:∀i,Measurable (T i):=fun i=> P.measurable_T i (hf i)
  have hmF:=genericVectorSq_measurable hmT
  have hmG:=genericVectorSq_measurable hf
  let A:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*B^2
  have hA:A≠⊤:=ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hBt)
  have hFb:∀x,F x ≤ A:=fun x=> genericVectorSq_le_bound (fun i x=> P.bounded_T i (hB i) x) x
  have hTest:∀h:V → ℝ,Measurable h → Integrable h volume → (∀x,0 ≤ h x) → (∃M:ℝ,∀x,h x ≤ M) → 
      (∫⁻x,F x*ENNReal.ofReal (h x)) ≤ D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi h0 hBound
    refine (P.weightedPayment f hf hm).trans ?_
    let K:=P.M (fun x=> ENNReal.ofReal (h x))
    have hmK:Measurable K:=P.measurable_M hm.ennreal_ofReal
    have hHold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hq) hmG.aemeasurable hmK.aemeasurable
    have hK:=P.strong_M hs hm.ennreal_ofReal
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (h0 _) (by linarith:0 ≤ s)] at hK
    have hK':(∫⁻x,(K x)^s)^(1/s) ≤ (P.C s*(∫⁻x,ENNReal.ofReal ((h x)^s)))^(1/s):=ENNReal.rpow_le_rpow hK (by positivity)
    refine (hHold.trans (mul_le_mul_right hK' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D C
    ring
  have hh:=generic_positive_dual_moment hmF hA hFb hq D hTest
  refine hh.trans_eq ?_
  unfold D C
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show 1/q*q=1 by field_simp [ne_of_gt (by linarith:0 < q)],ENNReal.rpow_one]
  congr 2
  unfold s
  field_simp [ne_of_gt (by linarith:0 < q),ne_of_gt (by linarith:0 < q-1)]  <;>  ring

theorem vectorBelowTwo (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){B:ℝ≥0∞}
    (hB:∀i x,f i x ≤ B)(hBt:B≠⊤){p:ℝ}(hp:1 < p)(hp2:p < 2):
    (∫⁻x,(genericVectorSq (fun i=> P.T i (f i)) x)^(p/2)) ≤ 
      (P.C ((p/(p-1)/2)/(p/(p-1)/2-1)))^((p/(p-1)/2-1)*(p-1))*(∫⁻x,(genericVectorSq f x)^(p/2)):=by
  let s:=p/(p-1)
  have hs:2 < s:=(lt_div_iff₀ (by linarith:0 < p-1)).2 (by linarith)
  let q:=s/2
  have hq:1 < q:=by unfold q;linarith
  let C:ℝ≥0∞:=(P.C (q/(q-1)))^(q-1)
  let T:=fun i=> P.T i (f i)
  have hmT:∀i,Measurable (T i):=fun i=> P.measurable_T i (hf i)
  let D:=C^(1/s)*(∫⁻x,(genericVectorSq f x)^(p/2))^(1/p)
  have hTest:∀g:I → V → ℝ≥0∞,(∀i,Measurable (g i)) → (∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x ≤ A) → 
      (∫⁻x,∑i,T i x*g i x) ≤ D*(∫⁻x,(genericVectorSq g x)^(s/2))^(1/s):=by
    intro g hg hBg
    obtain ⟨A,hA,hBA⟩:=hBg
    let L:=fun i=> P.T i (g i)
    have hmL:∀i,Measurable (L i):=fun i=> P.measurable_T i (hg i)
    have hSwap:(∫⁻x,∑i,T i x*g i x)=∫⁻x,∑i,f i x*L i x:=by
      rw [lintegral_finsetSum (f:=fun i x=>T i x*g i x) _ (fun i _=> (hmT i).mul (hg i)),lintegral_finsetSum (f:=fun i x=>f i x*L i x) _ (fun i _=> (hf i).mul (hmL i))]
      exact Finset.sum_congr rfl (fun i _=> P.T_pair i (hf i) (hg i))
    rw [hSwap]
    refine (lintegral_mono (genericVectorSq_cauchy f L)).trans ?_
    let F:=fun x=> (genericVectorSq f x)^(1/2:ℝ)
    let G:=fun x=> (genericVectorSq L x)^(1/2:ℝ)
    have hmF:Measurable F:=(genericVectorSq_measurable hf).pow_const _
    have hmG:Measurable G:=(genericVectorSq_measurable hmL).pow_const _
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hp) hmF.aemeasurable hmG.aemeasurable
    change (∫⁻x,F x*G x) ≤ (∫⁻x,(F x)^p)^(1/p)*(∫⁻x,(G x)^s)^(1/s) at hh
    unfold F G at hh
    simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,show (1/2:ℝ)*s=s/2 by ring] at hh
    have hL:=P.vectorAboveTwo g hg hBA hA hq
    have hL':(∫⁻x,(genericVectorSq L x)^(s/2))^(1/s) ≤ (C*(∫⁻x,(genericVectorSq g x)^(s/2)))^(1/s):=
      ENNReal.rpow_le_rpow hL (by positivity)
    refine (hh.trans (mul_le_mul_right hL' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D
    ring
  have h:=generic_positive_vector_dual hmT hBt (fun i x=> P.bounded_T i (hB i) x) hp D hTest
  refine h.trans_eq ?_
  unfold D C
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  simp_rw [←ENNReal.rpow_mul]
  rw [show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0 < p)],ENNReal.rpow_one]
  congr 2
  unfold q s
  have h0:p≠0:=by linarith
  have h1:p-1≠0:=by linarith
  field_simp [h0,h1]  <;>  ring

def vectorC (p:ℝ):ℝ≥0∞:=
  if 2 < p then (P.C ((p/2)/(p/2-1)))^(p/2-1)
  else if p < 2 then (P.C ((p/(p-1)/2)/(p/(p-1)/2-1)))^((p/(p-1)/2-1)*(p-1))
  else 1

lemma vectorC_finite {p:ℝ}(hp:1 < p):P.vectorC p≠⊤:=by
  unfold vectorC
  split_ifs with h h'
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (P.finite_C ((lt_div_iff₀ (by linarith:0 < p/2-1)).2 (by linarith)))
  · have hs:2 < p/(p-1):=(lt_div_iff₀ (by linarith:0 < p-1)).2 (by linarith)
    exact ENNReal.rpow_ne_top_of_nonneg (mul_nonneg (by linarith) (by linarith))
      (P.finite_C ((lt_div_iff₀ (by linarith:0 < p/(p-1)/2-1)).2 (by linarith)))
  · exact ENNReal.one_ne_top

theorem vector_all_p (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){B:ℝ≥0∞}
    (hB:∀i x,f i x ≤ B)(hBt:B≠⊤){p:ℝ}(hp:1 < p):
    (∫⁻x,(genericVectorSq (fun i=> P.T i (f i)) x)^(p/2)) ≤ 
      P.vectorC p*(∫⁻x,(genericVectorSq f x)^(p/2)):=by
  unfold vectorC
  split_ifs with h h'
  · exact P.vectorAboveTwo f hf hB hBt (by linarith)
  · exact P.vectorBelowTwo f hf hB hBt hp h'
  have he:p=2:=by linarith
  subst p
  simp only [div_self (by norm_num: (2:ℝ)≠0),ENNReal.rpow_one,one_mul,genericVectorSq]
  rw [lintegral_finsetSum _ (fun i _=> ((P.measurable_T i (hf i)).pow_const (2:ℕ))),
    lintegral_finsetSum _ (fun i _=> ((hf i).pow_const (2:ℕ)))]
  apply Finset.sum_le_sum
  intro i hi
  refine (lintegral_mono (P.square_T i (hf i))).trans ?_
  have hE:∫⁻x,P.T i (fun x=> (f i x)^2) x=∫⁻x,(f i x)^2*P.T i (fun _=> 1) x:=by
    simpa only [mul_one] using P.T_pair i ((hf i).pow_const (2:ℕ)) (measurable_const (a:=(1:ℝ≥0∞)))
  rw [hE]
  exact lintegral_mono fun x=> (mul_le_mul_right (P.bounded_T i (fun _=> le_rfl) x) _).trans_eq (mul_one _)

end PositiveKernelFamily
end
end Directional

end

/-! ## Directional.DyadicProbability -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Finset Real R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1400000

abbrev PosRadius:={r:ℝ//0 < r}
def boxProbability (r:PosRadius):Measure ℝ:=
  (ENNReal.ofReal (2*r.val))⁻¹ • (volume.restrict (Icc (-r.val) r.val))
instance boxProbability_prob (r:PosRadius):IsProbabilityMeasure (boxProbability r):=by
  constructor
  unfold boxProbability
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc,show r.val- -r.val=2*r.val by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) r.property)).ne' ENNReal.ofReal_ne_top
lemma boxProbability_symm (r:PosRadius):Measure.map (fun s:ℝ=> -s) (boxProbability r)=boxProbability r:=by
  unfold boxProbability
  rw [Measure.map_smul _ measurable_neg.aemeasurable]
  have h:MeasurePreserving (fun s:ℝ=> -s) (volume.restrict (Icc (-r.val) r.val)) (volume.restrict (Icc (-r.val) r.val)):=by
    have H:=(Measure.measurePreserving_neg (volume:Measure ℝ)).restrict_preimage (measurableSet_Icc:MeasurableSet (Icc (-r.val) r.val))
    have he:(fun s:ℝ=> -s) ⁻¹' Icc (-r.val) r.val=Icc (-r.val) r.val:=by
      ext x
      change (-r.val ≤  -x ∧ -x ≤ r.val)↔(-r.val ≤ x ∧ x ≤ r.val)
      constructor  <;>  rintro ⟨h1,h2⟩  <;>  constructor  <;>  linarith
    rwa [he] at H
  rw [h.map_eq]

def dyadicExpand (r:PosRadius)(k:ℕ):PosRadius:=⟨(2:ℝ)^k*r.val,mul_pos (by positivity) r.property⟩
def dyadicProbWeight (k:ℕ):ℝ≥0∞:=(2:ℝ≥0∞)⁻¹^(k+1)
lemma dyadicProbWeight_sum:(∑'k,dyadicProbWeight k)=1:=by
  unfold dyadicProbWeight
  rw [ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
def dyadicProbability (r:PosRadius):Measure ℝ:=
  Measure.sum (fun k:ℕ=> dyadicProbWeight k • boxProbability (dyadicExpand r k))
instance dyadicProbability_prob (r:PosRadius):IsProbabilityMeasure (dyadicProbability r):=by
  constructor
  unfold dyadicProbability
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,dyadicProbWeight_sum]
lemma dyadicProbability_symm (r:PosRadius):Measure.map (fun s:ℝ=> -s) (dyadicProbability r)=dyadicProbability r:=by
  ext s hs
  unfold dyadicProbability
  rw [Measure.map_apply measurable_neg hs,Measure.sum_apply _ (hs.preimage measurable_neg),Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  congr 1
  rw [←Measure.map_apply measurable_neg hs,boxProbability_symm]

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
    [MeasureSpace V][BorelSpace V][(volume:Measure V).IsAddHaarMeasure]

def positiveAxisConv (ν:Measure ℝ)(u:V)(f:V → ℝ≥0∞)(x:V):ℝ≥0∞:=
  ∫⁻s,f (x+s•u) ∂ν
lemma positiveAxisConv_measurable (ν:Measure ℝ)[SigmaFinite ν](u:V){f:V → ℝ≥0∞}(hf:Measurable f):
    Measurable (positiveAxisConv ν u f):=
  (hf.comp (measurable_fst.add (measurable_snd.smul_const u))).lintegral_prod_right'
lemma positiveAxisConv_bound (ν:Measure ℝ)[IsProbabilityMeasure ν](u:V){f:V → ℝ≥0∞}{B:ℝ≥0∞}
    (hB:∀x,f x ≤ B)(x:V):positiveAxisConv ν u f x ≤ B:=
  (lintegral_mono (fun s=> hB _)).trans_eq (by simp)
lemma positiveAxisConv_square (ν:Measure ℝ)[IsProbabilityMeasure ν](u:V){f:V → ℝ≥0∞}
    (hf:Measurable f)(x:V):(positiveAxisConv ν u f x)^2 ≤ positiveAxisConv ν u (fun x=> (f x)^2) x:=by
  unfold positiveAxisConv
  have h:=lintegral_prob_power_le ν (fun s:ℝ=> f (x+s•u))
    (hf.comp (measurable_const.add (measurable_id.smul_const _))) (m:=2) (by norm_num)
  simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
lemma positiveAxisConv_pair (ν:Measure ℝ)[SigmaFinite ν](hν:Measure.map (fun s:ℝ=> -s) ν=ν)
    (u:V){f g:V → ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    (∫⁻x,positiveAxisConv ν u f x*g x)=(∫⁻x,f x*positiveAxisConv ν u g x):=by
  let A:V×ℝ → ℝ≥0∞:=fun p=> f (p.1+p.2•u)*g p.1
  let B:V×ℝ → ℝ≥0∞:=fun p=> f p.1*g (p.1-p.2•u)
  have hmA:Measurable A:=(hf.comp (measurable_fst.add (measurable_snd.smul_const u))).mul (hg.comp measurable_fst)
  have hmB:Measurable B:=(hf.comp measurable_fst).mul (hg.comp (measurable_fst.sub (measurable_snd.smul_const u)))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod A hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveAxisConv A
      exact (lintegral_mul_const _ (hf.comp (measurable_const.add (measurable_id.smul_const u)))).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm A hmA.aemeasurable,lintegral_prod_symm B hmB.aemeasurable]
      apply lintegral_congr
      intro s
      have hM:=measurePreserving_add_right (volume:Measure V) (-s•u)
      have hMe:Measurable (fun x:V=> A (x,s)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      have he:∀x:V,A (x+ -s•u,s)=B (x,s):=by
        intro x
        unfold A B
        rw [neg_smul,←sub_eq_add_neg,sub_add_cancel]
      simp_rw [he] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod B hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B positiveAxisConv
      have hMe:Measurable (fun s:ℝ=> g (x-s•u)):=hg.comp (measurable_const.sub (measurable_id.smul_const u))
      change (∫⁻s:ℝ,f x*g (x-s•u) ∂ν)=_
      rw [lintegral_const_mul _ hMe]
      congr 1
      conv_lhs=> rw [←hν]
      rw [lintegral_map hMe measurable_neg]
      simp_rw [neg_smul,sub_neg_eq_add]

lemma boxProbability_axisConv (r:PosRadius)(u:V)(f:V → ℝ≥0∞)(x:V):
    positiveAxisConv (boxProbability r) u f x=lineAverage f x u r.val:=by
  unfold positiveAxisConv boxProbability lineAverage
  rw [lintegral_smul_measure,smul_eq_mul]
lemma dyadicProbability_axisConv (r:PosRadius)(u:V)(f:V → ℝ≥0∞)(x:V):
    positiveAxisConv (dyadicProbability r) u f x=
      ∑'k,dyadicProbWeight k*lineAverage f x u (dyadicExpand r k).val:=by
  unfold positiveAxisConv dyadicProbability
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul]
  apply tsum_congr
  intro k
  change dyadicProbWeight k*positiveAxisConv (boxProbability (dyadicExpand r k)) u f x=_
  rw [boxProbability_axisConv]
lemma dyadicProbability_axisConv_le_max (r:PosRadius)(u:V)(f:V → ℝ≥0∞)(x:V):
    positiveAxisConv (dyadicProbability r) u f x ≤ lineMax {u} f x:=by
  rw [dyadicProbability_axisConv]
  refine (ENNReal.tsum_le_tsum fun k=> mul_le_mul_right
    (lineAverage_le {u} f x (by simp) (dyadicExpand r k).property) _).trans_eq ?_
  rw [ENNReal.tsum_mul_right,dyadicProbWeight_sum,one_mul]

lemma kernelAxisStrong {p:ℝ}(hp:1 < p)(u:V){f:V → ℝ≥0∞}(hf:Measurable f):
    (∫⁻x,(lineMax {u} f x)^p) ≤ ENNReal.ofReal ((realStrongC p)^p)*(∫⁻x,(f x)^p):=by
  by_cases h:(∫⁻x,(f x)^p)=⊤
  · have hpp:0<p:=by linarith
    have hp1:0<p-1:=by linarith
    have hc:0<realStrongC p:=by unfold realStrongC;exact Real.rpow_pos_of_pos (by positivity) _
    have hP:ENNReal.ofReal ((realStrongC p)^p)≠0:=(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne'
    rw [h,ENNReal.mul_top hP]
    exact le_top
  exact (actual_single_axis_strong volume u hp f hf.aemeasurable h).2

/-- Actual positive dyadic-interval mixture receiver in any Euclidean
direction. It is an explicit sum of normalized centered intervals. -/
def dyadicAxisFamily {I:Type*}[Fintype I](u:V)(r:I → PosRadius):PositiveKernelFamily I V where
  T:=fun i=> positiveAxisConv (dyadicProbability (r i)) u
  M:=lineMax {u}
  C:=fun p=> ENNReal.ofReal ((realStrongC p)^p)
  measurable_T:=fun i {f} h=> positiveAxisConv_measurable _ u h
  measurable_M:=fun {f} h=> actual_lineMax_singleton_measurable h u
  bounded_T:=fun i {f b} h=> positiveAxisConv_bound _ u h
  square_T:=fun i {f} h=> positiveAxisConv_square _ u h
  T_pair:=fun i {f g} h1 h2=> positiveAxisConv_pair _ (dyadicProbability_symm _) u h1 h2
  T_le_M:=fun i {f} _ x=> dyadicProbability_axisConv_le_max (r i) u f x
  strong_M:=fun {p} hp {f} hf=> kernelAxisStrong hp u hf
  finite_C:=fun {_} _=> ENNReal.ofReal_ne_top

end
end Directional

end

/-! ## Directional.PositiveFactorization -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

variable {X:Type*}[MeasurableSpace X]

lemma measurableHolder_product (μ:Measure X){f g:X → ℝ≥0∞}(hf:Measurable f)(hg:Measurable g)
    {a b:ℝ}(ha:0 < a)(hb:0 < b)(hab:a+b=1):
    (∫⁻x,(f x)^a*(g x)^b ∂μ) ≤ (∫⁻x,f x ∂μ)^a*(∫⁻x,g x ∂μ)^b:=by
  have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.holderConjugate_one_div ha hb hab)
    (hf.pow_const a).aemeasurable (hg.pow_const b).aemeasurable
  simp only [Pi.mul_apply] at h
  simp_rw [←ENNReal.rpow_mul,show a*(1/a)=1 by field_simp [ha.ne'],
    show b*(1/b)=1 by field_simp [hb.ne'],ENNReal.rpow_one] at h
  have he:1/(1/a)=a:=by field_simp [ha.ne']
  have he':1/(1/b)=b:=by field_simp [hb.ne']
  rw [he,he'] at h
  exact h

def PositiveMultiplicative (T:(X → ℝ≥0∞) → X → ℝ≥0∞):Prop:=
  ∀{f g:X → ℝ≥0∞},Measurable f → Measurable g → ∀{a b:ℝ},0 < a → 0 < b → a+b=1 → 
    ∀x,T (fun x=> (f x)^a*(g x)^b) x ≤ (T f x)^a*(T g x)^b

def PositiveMeasurable (T:(X → ℝ≥0∞) → X → ℝ≥0∞):Prop:=
  ∀{f:X → ℝ≥0∞},Measurable f → Measurable (T f)
def PositiveMonotone (T:(X → ℝ≥0∞) → X → ℝ≥0∞):Prop:=
  ∀{f g:X → ℝ≥0∞},f ≤ g → T f ≤ T g

theorem PositiveMultiplicative.compose {T U:(X → ℝ≥0∞) → X → ℝ≥0∞}
    (hT:PositiveMultiplicative T)(hU:PositiveMultiplicative U)(hmU:PositiveMeasurable U)
    (hmon:PositiveMonotone T):PositiveMultiplicative (T∘U):=by
  intro f g hf hg a b ha hb hab x
  exact (hmon (hU hf hg ha hb hab) x).trans (hT (hmU hf) (hmU hg) ha hb hab x)

lemma two_term_holder (u v s t:ℝ≥0∞){a b:ℝ}(ha:0 < a)(hb:0 < b)(hab:a+b=1):
    u^a*s^b+v^a*t^b ≤ (u+v)^a*(s+t)^b:=by
  letI:MeasurableSpace Bool:=⊤
  letI:MeasurableSingletonClass Bool:=⟨fun _=> by trivial⟩
  let f:Bool → ℝ≥0∞:=fun k=> if k then u else v
  let g:Bool → ℝ≥0∞:=fun k=> if k then s else t
  have h:=measurableHolder_product (Measure.count:Measure Bool) (measurable_of_countable f) (measurable_of_countable g) ha hb hab
  simpa only [lintegral_count,tsum_fintype,Fintype.sum_bool,f,g,if_true,Bool.false_eq_true,if_false] using h

theorem PositiveMultiplicative.add {T U:(X → ℝ≥0∞) → X → ℝ≥0∞}
    (hT:PositiveMultiplicative T)(hU:PositiveMultiplicative U):
    PositiveMultiplicative (fun f x=> T f x+U f x):=by
  intro f g hf hg a b ha hb hab x
  exact (add_le_add (hT hf hg ha hb hab x) (hU hf hg ha hb hab x)).trans (two_term_holder _ _ _ _ ha hb hab)

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

lemma lineAverage_multiplicative (u:V)(r:PosRadius){f g:V → ℝ≥0∞}(hf:Measurable f)(hg:Measurable g)
    {a b:ℝ}(ha:0 < a)(hb:0 < b)(hab:a+b=1)(x:V):
    lineAverage (fun y=> (f y)^a*(g y)^b) x u r.val ≤ 
      (lineAverage f x u r.val)^a*(lineAverage g x u r.val)^b:=by
  simp_rw [←boxProbability_axisConv]
  unfold positiveAxisConv
  exact measurableHolder_product (boxProbability r) (hf.comp (measurable_const.add (measurable_id.smul_const u)))
    (hg.comp (measurable_const.add (measurable_id.smul_const u))) ha hb hab

theorem lineMax_multiplicative (S:Set V):PositiveMultiplicative (lineMax S):=by
  intro f g hf hg a b ha hb hab x
  unfold lineMax
  apply iSup_le
  intro u
  apply iSup_le
  intro r
  refine (lineAverage_multiplicative u.val r hf hg ha hb hab x).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (lineAverage_le _ f x u.property r.property) ha.le)
    (ENNReal.rpow_le_rpow (lineAverage_le _ g x u.property r.property) hb.le)

lemma lineMax_monotone_data (S:Set V):PositiveMonotone (lineMax S):=by
  intro f g h x
  unfold lineMax
  refine iSup_le (fun u=> iSup_le fun r=> ?_ )
  have hR:lineAverage f x u.val r.val ≤ lineAverage g x u.val r.val:=by
    unfold lineAverage
    exact mul_le_mul_right (lintegral_mono fun y=> h _) _
  exact hR.trans (lineAverage_le S g x u.property r.property)

lemma lineMax_measurable_data {S:Set V}(hS:S.Countable):PositiveMeasurable (lineMax S):=
  fun h=> actual_lineMax_countable_measurable S hS h

end
end Directional

end

/-! ## Directional.SequenceInterpolation -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {X I:Type*}[MeasurableSpace X][Fintype I]

def seqSup (T:I → (X → ℝ≥0∞) → X → ℝ≥0∞)(f:I → X → ℝ≥0∞)(x:X):ℝ≥0∞:=⨆i,T i (f i) x
def seqSquare (g:I → X → ℝ≥0∞)(x:X):ℝ≥0∞:=(∑i,(g i x)^2)^(1/2:ℝ)
lemma seqSquare_measurable {g:I → X → ℝ≥0∞}(hg:∀i,Measurable (g i)):Measurable (seqSquare g):=
  (Finset.univ.measurable_sum (fun i _=> (hg i).pow_const 2)).pow_const _
lemma seqSquare_finite {g:I → X → ℝ≥0∞}(hg:∀i x,g i x≠⊤)(x:X):seqSquare g x≠⊤:=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.sum_ne_top.mpr (fun i _=> ENNReal.pow_ne_top (hg i x)))
lemma seqSquare_sq (g:I → X → ℝ≥0∞)(x:X):(seqSquare g x)^2=∑i,(g i x)^2:=by
  unfold seqSquare
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num
lemma seqSquare_ge (g:I → X → ℝ≥0∞)(x:X)(i:I):g i x ≤ seqSquare g x:=by
  have h:(g i x)^2 ≤ ∑j,(g j x)^2:=Finset.single_le_sum (f:=fun j:I=>(g j x)^2) (fun _ _=>bot_le) (mem_univ i)
  have h':=(ENNReal.rpow_le_rpow h (by norm_num:0 ≤ (1/2:ℝ)))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one] at h'
  exact h'

def seqFactor (g:I → X → ℝ≥0∞)(p:ℝ)(i:I)(x:X):ℝ≥0∞:=
  (g i x)^(2/p)*(seqSquare g x)^(1-2/p)
lemma seqFactor_measurable {g:I → X → ℝ≥0∞}(hg:∀i,Measurable (g i))(p:ℝ)(i:I):
    Measurable (seqFactor g p i):=(hg i).pow_const _ |>.mul ((seqSquare_measurable hg).pow_const _)

lemma seqFactor_identity {g:I → X → ℝ≥0∞}(hg:∀i x,g i x≠⊤){p:ℝ}(hp:0 < p)(hp2:p < 2)(x:X)(i:I):
    g i x=(seqFactor g p i x)^(p/2)*(seqSquare g x)^(1-p/2):=by
  let G:=seqSquare g x
  have hGt:G≠⊤:=seqSquare_finite hg x
  have h:0 < 1-p/2:=by linarith
  by_cases hG:G=0
  · have hi:g i x=0:=le_antisymm ((seqSquare_ge g x i).trans_eq hG) bot_le
    change g i x=((g i x)^(2/p)*G^(1-2/p))^(p/2)*G^(1-p/2)
    rw [hi,hG,ENNReal.zero_rpow_of_pos h,mul_zero]
  change g i x=((g i x)^(2/p)*G^(1-2/p))^(p/2)*G^(1-p/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show (2/p)*(p/2)=1 by field_simp [hp.ne'],ENNReal.rpow_one,mul_assoc,
    ←ENNReal.rpow_add _ _ hG hGt]
  have he:(1-2/p)*(p/2)+(1-p/2)=0:=by field_simp [hp.ne'] <;> ring
  rw [he,ENNReal.rpow_zero,mul_one]

lemma seqFactor_energy {g:I → X → ℝ≥0∞}(hg:∀i x,g i x≠⊤){p:ℝ}(hp:0 < p)(hp2:p < 2)(x:X):
    (∑i,(seqFactor g p i x)^p)=(seqSquare g x)^p:=by
  let G:=seqSquare g x
  have hGt:G≠⊤:=seqSquare_finite hg x
  by_cases hG:G=0
  · have hi:∀i,g i x=0:=fun i=> le_antisymm ((seqSquare_ge g x i).trans_eq hG) bot_le
    change (∑i,((g i x)^(2/p)*G^(1-2/p))^p)=G^p
    simp [hi,hG,ENNReal.zero_rpow_of_pos hp,ENNReal.zero_rpow_of_pos (show 0 < 2/p by positivity)]
  have he:∀i,(seqFactor g p i x)^p=(g i x)^2*G^(p-2):=by
    intro i
    unfold seqFactor
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      show 2/p*p=2 by field_simp [hp.ne'],show (1-2/p)*p=p-2 by field_simp [hp.ne'] <;> ring]
    rw [←ENNReal.rpow_natCast]
    rfl
  simp_rw [he]
  rw [←Finset.sum_mul,←seqSquare_sq g x]
  change G^2*G^(p-2)=G^p
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_add _ _ hG hGt]
  congr 1
  norm_num <;> ring

lemma seqSquare_dominates_lp {g:I → X → ℝ≥0∞}{p:ℝ}(hp:2 ≤ p)(x:X):
    (∑i,(g i x)^p) ≤ (seqSquare g x)^p:=by
  let G:=seqSquare g x
  have hE:∀i,(g i x)^p=(g i x)^2*(g i x)^(p-2):=by
    intro i
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)]
    congr 1
    norm_num <;> ring
  calc
    _ ≤ ∑i,(g i x)^2*G^(p-2):=Finset.sum_le_sum fun i _=> by
      rw [hE i]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (seqSquare_ge g x i) (by linarith)) _
    _=G^2*G^(p-2):=by rw [←Finset.sum_mul,seqSquare_sq]
    _=G^p:=by
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)]
      congr 1
      norm_num <;> ring

lemma seqSup_energy_sum (μ:Measure X)(T:I → (X → ℝ≥0∞) → X → ℝ≥0∞)
    (hm:∀i,PositiveMeasurable (T i))(f:I → X → ℝ≥0∞)(hf:∀i,Measurable (f i))
    {p:ℝ}(hp:0 < p)(B:ℝ≥0∞)
    (hB:∀i,(∫⁻x,T i (f i) x^p ∂μ) ≤ B*(∫⁻x,f i x^p ∂μ)):
    (∫⁻x,seqSup T f x^p ∂μ) ≤ B*(∫⁻x,∑i,f i x^p ∂μ):=by
  have hpw:∀x,(seqSup T f x)^p ≤ ∑i,T i (f i) x^p:=by
    intro x
    unfold seqSup
    rw [ennreal_rpow_isup _ hp]
    exact iSup_le fun i=>Finset.single_le_sum (f:=fun j:I=>T j (f j) x^p) (fun _ _=>bot_le) (mem_univ i)
  refine (lintegral_mono hpw).trans ?_
  rw [lintegral_finsetSum _ (fun i _=> (hm i (hf i)).pow_const _),
    lintegral_finsetSum _ (fun i _=> (hf i).pow_const _),Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=> hB i)

/-- Source §6 exact low-p nonlinear interpolation: all maxima stay
positive, no linearization or sequence independence assumption. Energy
constants A and B are the actual p-th powers of the scalar norms. -/
theorem positive_sequence_interpolation (μ:Measure X)(T:I → (X → ℝ≥0∞) → X → ℝ≥0∞)
    (U:(X → ℝ≥0∞) → X → ℝ≥0∞)(hm:∀i,PositiveMeasurable (T i))(hmU:PositiveMeasurable U)
    (hMult:∀i,PositiveMultiplicative (T i))(hDom:∀i f x,T i f x ≤ U f x)
    (g:I → X → ℝ≥0∞)(hg:∀i,Measurable (g i))(hgFin:∀i x,g i x≠⊤){p:ℝ}(hp:1 < p)(hp2:p < 2)
    (A B:ℝ≥0∞)
    (hA:∀f:X → ℝ≥0∞,Measurable f → (∫⁻x,U f x^p ∂μ) ≤ A*(∫⁻x,f x^p ∂μ))
    (hB:∀i (f:X → ℝ≥0∞),Measurable f → (∫⁻x,T i f x^p ∂μ) ≤ B*(∫⁻x,f x^p ∂μ)):
    (∫⁻x,(seqSup T g x)^p ∂μ) ≤ B^(p/2)*A^(1-p/2)*(∫⁻x,(seqSquare g x)^p ∂μ):=by
  let a:=p/2
  let b:=1-p/2
  have ha:0 < a:=by unfold a;linarith
  have hb:0 < b:=by unfold b;linarith
  have hab:a+b=1:=by unfold a b;ring
  let G:=seqSquare g
  let V:=seqFactor g p
  let F:=seqSup T V
  have hmG:Measurable G:=seqSquare_measurable hg
  have hmV:∀i,Measurable (V i):=fun i=> seqFactor_measurable hg p i
  have hmF:Measurable F:=Measurable.iSup (fun i=> hm i (hmV i))
  have hPt:∀x,seqSup T g x ≤ (F x)^a*(U G x)^b:=by
    intro x
    unfold seqSup
    apply iSup_le
    intro i
    have he:g i=fun x=> (V i x)^a*(G x)^b:=funext fun x=> seqFactor_identity hgFin (by linarith) hp2 x i
    have h:=hMult i (hmV i) hmG ha hb hab x
    rw [←he] at h
    exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow (le_iSup (fun i=> T i (V i) x) i) ha.le)
      (ENNReal.rpow_le_rpow (hDom i G x) hb.le))
  have hPow:∀x,(seqSup T g x)^p ≤ (F x^p)^a*(U G x^p)^b:=by
    intro x
    refine (ENNReal.rpow_le_rpow (hPt x) (by linarith)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul]
    congr 2  <;>  ring
  let E:=∫⁻x,G x^p ∂μ
  refine (lintegral_mono hPow).trans ?_
  refine (measurableHolder_product μ (hmF.pow_const p) ((hmU hmG).pow_const p) ha hb hab).trans ?_
  have hV:=seqSup_energy_sum μ T hm V hmV (by linarith:0 < p) B (fun i=> hB i (V i) (hmV i))
  have hEq:∀x,∑i,V i x^p=G x^p:=fun x=> seqFactor_energy hgFin (by linarith) hp2 x
  simp_rw [hEq] at hV
  have hG:=hA G hmG
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hV ha.le) (ENNReal.rpow_le_rpow hG hb.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.mul_rpow_of_nonneg _ _ hb.le]
  change B^a*E^a*(A^b*E^b)=B^a*A^b*E
  rw [show B^a*E^a*(A^b*E^b)=B^a*A^b*(E^a*E^b) by ring,
    ←ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le,hab,ENNReal.rpow_one]

end
end Directional

end

/-! ## Directional.PolynomialProfile -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000

def unitRadius:PosRadius:=⟨1,by norm_num⟩
def polynomialProfile (s:ℝ):ℝ≥0∞:=ENNReal.ofReal ((1+|s|)^2)⁻¹
lemma polynomialProfile_measurable:Measurable polynomialProfile:=by
  unfold polynomialProfile
  fun_prop

def dyadicDensity (k:ℕ)(s:ℝ):ℝ≥0∞:=
  (Icc (-(2:ℝ)^k) ((2:ℝ)^k)).indicator
    (fun _=> dyadicProbWeight k*(ENNReal.ofReal (2*(2:ℝ)^k))⁻¹) s
lemma dyadicDensity_measurable (k:ℕ):Measurable (dyadicDensity k):=
  measurable_const.indicator measurableSet_Icc

lemma dyadicDensity_coeff (k:ℕ):
    dyadicProbWeight k*(ENNReal.ofReal (2*(2:ℝ)^k))⁻¹=
      ENNReal.ofReal (1/(4*((2:ℝ)^k)^2)):=by
  have he:dyadicProbWeight k=ENNReal.ofReal (((2:ℝ)⁻¹)^(k+1)):=by
    unfold dyadicProbWeight
    rw [ENNReal.ofReal_pow (by norm_num:0 ≤ (2:ℝ)⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num:0 < (2:ℝ)),ENNReal.ofReal_ofNat]
  rw [he,←ENNReal.ofReal_inv_of_pos (by positivity:0 < 2*(2:ℝ)^k),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [inv_pow,pow_succ]
  field_simp
   <;>  ring

/-- Every physical point is charged to one actual dyadic interval.
The precise factor 16 comes from the normalized interval probability
and the geometric weights, not from a dimension-dependent overlap. -/
lemma polynomialProfile_le_density (s:ℝ):polynomialProfile s ≤ 16*(∑'k,dyadicDensity k s):=by
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt |s| (by norm_num:1 < (2:ℝ))
  have hex:∃k:ℕ,|s| ≤ (2:ℝ)^k:=⟨N,hN.le⟩
  let k:=Nat.find hex
  have hk:|s| ≤ (2:ℝ)^k:=Nat.find_spec hex
  have h2:(2:ℝ)^k ≤ 2*(1+|s|):=by
    cases h:k with
    |zero =>  rw [pow_zero];linarith [abs_nonneg s]
    |succ j => 
      have hlt:j < k:=by rw [h];omega
      have hprev:¬ |s| ≤ (2:ℝ)^j:=Nat.find_min hex hlt
      rw [pow_succ]
      linarith [lt_of_not_ge hprev,abs_nonneg s]
  have hmem:s∈Icc (-(2:ℝ)^k) ((2:ℝ)^k):=abs_le.mp hk
  refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum (f:=fun j=> dyadicDensity j s) k) _)
  rw [dyadicDensity,indicator_of_mem hmem,dyadicDensity_coeff,polynomialProfile,
    ←ENNReal.ofReal_ofNat,
    ←ENNReal.ofReal_mul (by norm_num:0 ≤ (16:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  have hP:0 < (2:ℝ)^k:=by positivity
  have hS:0 < 1+|s|:=by linarith [abs_nonneg s]
  have hSq:((2:ℝ)^k)^2 ≤ (2*(1+|s|))^2:=pow_le_pow_left₀ hP.le h2 _
  change ((1+|s|)^2)⁻¹ ≤ 16*(1/(4*((2:ℝ)^k)^2))
  rw [←one_div,mul_one_div,div_le_div_iff₀ (by positivity:0 < (1+|s|)^2) (by positivity:0 < 4*((2:ℝ)^k)^2)]
  nlinarith [hSq]

lemma dyadicDensity_integral (k:ℕ){h:ℝ → ℝ≥0∞}(hm:Measurable h):
    (∫⁻s,dyadicDensity k s*h s)=dyadicProbWeight k*(∫⁻s,h s ∂boxProbability (dyadicExpand unitRadius k)):=by
  unfold dyadicDensity
  let A:=Icc (-(2:ℝ)^k) ((2:ℝ)^k)
  let c:=dyadicProbWeight k*(ENNReal.ofReal (2*(2:ℝ)^k))⁻¹
  have he:∀s:ℝ,A.indicator (fun _=> c) s*h s=A.indicator (fun s=> c*h s) s:=by
    intro s
    by_cases hs:s∈A  <;>  simp [hs]
  change (∫⁻s,A.indicator (fun _=> c) s*h s)=_
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Icc,lintegral_const_mul _ hm]
  unfold boxProbability dyadicExpand unitRadius c
  simp only [mul_one,lintegral_smul_measure,smul_eq_mul]
  ring

theorem polynomialProfile_lintegral {h:ℝ → ℝ≥0∞}(hm:Measurable h):
    (∫⁻s,polynomialProfile s*h s) ≤ 16*(∫⁻s,h s ∂dyadicProbability unitRadius):=by
  refine (lintegral_mono (fun s=> mul_le_mul_left (polynomialProfile_le_density s) _)).trans ?_
  have he:∀s:ℝ,16*(∑'k,dyadicDensity k s)*h s=16*(∑'k,dyadicDensity k s*h s):=by
    intro s;rw [mul_assoc,ENNReal.tsum_mul_right]
  simp_rw [he]
  rw [lintegral_const_mul _ (f:=fun x=>∑'k,dyadicDensity k x*h x) (Measurable.tsum (fun k=> (dyadicDensity_measurable k).mul hm)),
    lintegral_tsum (f:=fun k s=>dyadicDensity k s*h s) (fun k=> ((dyadicDensity_measurable k).mul hm).aemeasurable)]
  simp_rw [dyadicDensity_integral _ hm]
  unfold dyadicProbability
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul]
  exact le_rfl

lemma boxProbability_scale (r:PosRadius)(k:ℕ):
    Measure.map (fun s:ℝ=> r.val*s) (boxProbability (dyadicExpand unitRadius k))=
      boxProbability (dyadicExpand r k):=by
  unfold boxProbability
  rw [Measure.map_smul _ (f:=fun s:ℝ=>r.val*s) (measurable_const.mul measurable_id).aemeasurable]
  have hp:0 < r.val:=r.property
  let a:ℝ:=(2:ℝ)^k
  have ha:0 < a:=by unfold a;positivity
  have he:(volume:Measure ℝ).map (fun s=> r.val*s)=ENNReal.ofReal r.val⁻¹•volume:=by
    rw [Real.map_volume_mul_left hp.ne',abs_of_pos (inv_pos.mpr hp)]
  have hpre:(fun s:ℝ=> r.val*s) ⁻¹' Icc (-a*r.val) (a*r.val)=Icc (-a) a:=by
    ext s
    change (-a*r.val ≤ r.val*s ∧ r.val*s ≤ a*r.val)↔(-a ≤ s ∧ s ≤ a)
    simp_rw [mul_comm r.val s,mul_le_mul_iff_of_pos_right hp]
  have hmap:Measure.map (fun s:ℝ=> r.val*s) (volume.restrict (Icc (-a) a))=
      ENNReal.ofReal r.val⁻¹ • (volume.restrict (Icc (-a*r.val) (a*r.val))):=by
    rw [←hpre,←Measure.restrict_map (show Measurable (fun s:ℝ=>r.val*s) from measurable_const.mul measurable_id) measurableSet_Icc,he,
      Measure.restrict_smul]
  change (ENNReal.ofReal (2*(a*1)))⁻¹ • Measure.map (fun s:ℝ=> r.val*s) (volume.restrict (Icc (-(a*1)) (a*1)))=_
  rw [mul_one,hmap,smul_smul]
  have hmul:(ENNReal.ofReal (2*a))⁻¹*ENNReal.ofReal r.val⁻¹=(ENNReal.ofReal (2*(a*r.val)))⁻¹:=by
    rw [←ENNReal.ofReal_inv_of_pos (by positivity:0 < 2*a),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_inv_of_pos (by positivity:0 < 2*(a*r.val))]
    congr 1
    rw [mul_inv]
    ring
  rw [hmul]
  simp [dyadicExpand,a,neg_mul]
theorem dyadicProbability_scale (r:PosRadius):
    Measure.map (fun s:ℝ=> r.val*s) (dyadicProbability unitRadius)=dyadicProbability r:=by
  ext s hs
  unfold dyadicProbability
  have hm:Measurable (fun s:ℝ=> r.val*s):=measurable_const.mul measurable_id
  rw [Measure.map_apply hm hs,Measure.sum_apply _ (hs.preimage hm),Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  congr 1
  rw [←Measure.map_apply hm hs,boxProbability_scale r k]

end
end Directional

end

/-! ## Directional.ProductProfile -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def productProfile {n:ℕ}(z:Fin n → ℝ):ℝ≥0∞:=∏i,polynomialProfile (z i)
lemma productProfile_measurable (n:ℕ):Measurable (@productProfile n):=
  Finset.univ.measurable_prod (fun i _=> polynomialProfile_measurable.comp (measurable_pi_apply i))
def productDyadicProbability (n:ℕ):Measure (Fin n → ℝ):=
  Measure.pi (fun _=> dyadicProbability unitRadius)
instance productDyadicProbability_prob (n:ℕ):IsProbabilityMeasure (productDyadicProbability n):=by
  unfold productDyadicProbability
  infer_instance

def consSplit (n:ℕ):(Fin (n+1) → ℝ)≃ᵐ ℝ×(Fin n → ℝ):=
  MeasurableEquiv.piFinSuccAbove (fun _=> ℝ) 0
lemma consSplit_symm_val (n:ℕ)(s:ℝ)(z:Fin n → ℝ):
    (consSplit n).symm (s,z)=Fin.cons s z:=by
  unfold consSplit
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero] <;> rfl
lemma consSplit_volume (n:ℕ):MeasurePreserving (consSplit n) volume volume:=
  volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=> ℝ) 0
lemma consSplit_probability (n:ℕ):
    MeasurePreserving (consSplit n) (productDyadicProbability (n+1))
      ((dyadicProbability unitRadius).prod (productDyadicProbability n)):=
  measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=> dyadicProbability unitRadius) 0

lemma productProfile_cons {n:ℕ}(s:ℝ)(z:Fin n → ℝ):
    productProfile (Fin.cons s z)=polynomialProfile s*productProfile z:=by
  unfold productProfile
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

/-- The true tensor probability domination of the product polynomial
profile, with all dimensions and all nonnegative measurable data. -/
theorem productProfile_lintegral (n:ℕ)(h:(Fin n → ℝ) → ℝ≥0∞)(hm:Measurable h):
    (∫⁻z,productProfile z*h z) ≤ (16:ℝ≥0∞)^n*(∫⁻z,h z ∂productDyadicProbability n):=by
  induction n with
  |zero => 
    have hEmpty:IsEmpty (Fin 0):=inferInstance
    have hVol:(volume:Measure (Fin 0 → ℝ))=productDyadicProbability 0:=by
      rw [Measure.volume_pi_eq_dirac,show productDyadicProbability 0=Measure.dirac (fun i:Fin 0=> isEmptyElim i) from Measure.pi_of_empty _ _]
    simp [productProfile,hVol]
  |succ n ih => 
    let e:=consSplit n
    let H:ℝ×(Fin n → ℝ) → ℝ≥0∞:=fun z=> h (e.symm z)
    let J:=fun z:Fin n → ℝ=> ∫⁻s:ℝ,H (s,z) ∂dyadicProbability unitRadius
    have hmH:Measurable H:=hm.comp e.symm.measurable
    have hmJ:Measurable J:=hmH.lintegral_prod_left'
    have hV: (∫⁻z:Fin (n+1) → ℝ,productProfile z*h z)=
        ∫⁻z:ℝ×(Fin n → ℝ),polynomialProfile z.1*productProfile z.2*H z ∂(volume:Measure ℝ).prod volume:=by
      let A:=fun z:Fin (n+1) → ℝ=> productProfile z*h z
      have hmeas:Measurable A:=(productProfile_measurable _).mul hm
      rw [←((consSplit_volume n).symm e).lintegral_comp hmeas]
      apply lintegral_congr
      intro z
      unfold A H e
      rw [consSplit_symm_val,productProfile_cons]
    have hP:(∫⁻z:Fin (n+1) → ℝ,h z ∂productDyadicProbability (n+1))=
        ∫⁻z:Fin n → ℝ,J z ∂productDyadicProbability n:=by
      rw [←((consSplit_probability n).symm e).lintegral_comp hm]
      change (∫⁻z:ℝ×(Fin n → ℝ),H z ∂(dyadicProbability unitRadius).prod (productDyadicProbability n))=_
      rw [lintegral_prod_symm H hmH.aemeasurable]
    rw [hV,hP]
    have hmeas:Measurable (fun z:ℝ×(Fin n → ℝ)=> polynomialProfile z.1*productProfile z.2*H z):=
      ((polynomialProfile_measurable.comp measurable_fst).mul ((productProfile_measurable n).comp measurable_snd)).mul hmH
    rw [lintegral_prod_symm _ hmeas.aemeasurable]
    have hPay:∀z:Fin n → ℝ,(∫⁻s:ℝ,polynomialProfile s*productProfile z*H (s,z)) ≤ 16*(productProfile z*J z):=by
      intro z
      have hM:Measurable (fun s:ℝ=> H (s,z)):=hmH.comp (measurable_id.prodMk measurable_const)
      have he:∀s:ℝ,polynomialProfile s*productProfile z*H (s,z)=productProfile z*(polynomialProfile s*H (s,z)):=fun s=> by ring
      simp_rw [he]
      rw [lintegral_const_mul _ (f:=fun s=>polynomialProfile s*H (s,z)) (polynomialProfile_measurable.mul hM)]
      refine (mul_le_mul_right (polynomialProfile_lintegral hM) _).trans_eq ?_
      unfold J
      ring
    refine (lintegral_mono hPay).trans ?_
    rw [lintegral_const_mul _ (f:=fun z=>productProfile z*J z) ((productProfile_measurable n).mul hmJ),pow_succ]
    exact (mul_le_mul_right (ih J hmJ) _).trans_eq (by ring)

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
def productAxisAverage {n:ℕ}(u:Fin n → V)(r:Fin n → PosRadius)(f:V → ℝ≥0∞)(x:V):ℝ≥0∞:=
  ∫⁻z:Fin n → ℝ,f (x+∑i,((r i).val*z i)•u i) ∂productDyadicProbability n
-- Keep scalar multiplication and coordinate products explicit.
lemma productAxisAverage_measurable {n:ℕ}(u:Fin n → V)(r:Fin n → PosRadius){f:V → ℝ≥0∞}(hf:Measurable f):
    Measurable (productAxisAverage u r f):=by
  unfold productAxisAverage
  have hS:Measurable (fun z:V×(Fin n → ℝ)=> ∑i:Fin n,((r i).val*z.2 i)•u i):=
    Finset.univ.measurable_sum (fun i _=> (((measurable_pi_apply i).comp measurable_snd).const_mul _).smul_const _)
  exact (hf.comp (measurable_fst.add hS)).lintegral_prod_right'

/-- The literal product probability average factors into actual
one-coordinate probability averages, with no assumed independence of
the physical directions. -/
lemma productAxisAverage_succ {n:ℕ}(u:Fin (n+1) → V)(r:Fin (n+1) → PosRadius)(f:V → ℝ≥0∞)(hf:Measurable f)(x:V):
    productAxisAverage u r f x=
      positiveAxisConv (dyadicProbability (r 0)) (u 0)
        (productAxisAverage (fun i:Fin n=> u i.succ) (fun i:Fin n=> r i.succ) f) x:=by
  unfold productAxisAverage
  let e:=consSplit n
  let A:=fun z:Fin (n+1) → ℝ=> f (x+∑i:Fin (n+1),((r i).val*z i)•u i)
  have hmA:Measurable A:=hf.comp (measurable_const.add (Finset.univ.measurable_sum
    (fun i _=> ((measurable_pi_apply i).const_mul _).smul_const _)))
  change (∫⁻z,A z ∂productDyadicProbability (n+1))=_
  rw [←((consSplit_probability n).symm e).lintegral_comp hmA]
  let H:ℝ×(Fin n → ℝ) → ℝ≥0∞:=fun z=> A (e.symm z)
  have hmH:Measurable H:=hmA.comp e.symm.measurable
  change (∫⁻z,H z ∂(dyadicProbability unitRadius).prod (productDyadicProbability n))=_
  rw [lintegral_prod H hmH.aemeasurable]
  have he:∀s:ℝ,∀z:Fin n → ℝ,H (s,z)=
      f ((x+((r 0).val*s)•u 0)+∑i:Fin n,((r i.succ).val*z i)•u i.succ):=by
    intro s z
    unfold H A e
    rw [consSplit_symm_val,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    congr 1
    abel
  simp_rw [he]
  unfold positiveAxisConv
  have hm:Measurable (fun s:ℝ=> ∫⁻z:Fin n → ℝ,f ((x+s•u 0)+∑i:Fin n,((r i.succ).val*z i)•u i.succ) ∂productDyadicProbability n):=
    (productAxisAverage_measurable (fun i:Fin n=> u i.succ) (fun i:Fin n=> r i.succ) hf).comp
      (measurable_const.add (measurable_id.smul_const _))
  rw [←lintegral_map hm (show Measurable (fun s:ℝ=> (r 0).val*s) from measurable_const.mul measurable_id),dyadicProbability_scale (r 0)]

end
end Directional

end

/-! ## Directional.ActualCoordinateStrong -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasureSpace V][BorelSpace V]
  [(volume:Measure V).IsAddHaarMeasure]

def multiAxisStrong : (n:ℕ)→(Fin n→V)→(V→ℝ≥0∞)→V→ℝ≥0∞
  | 0, _ => id
  | n+1, u =>lineMax {u 0} ∘ multiAxisStrong n (fun i=>u i.succ)

theorem multiAxisStrong_measurable (n:ℕ)(u:Fin n→V):PositiveMeasurable (multiAxisStrong n u):=by
  induction n with
  |zero=>exact fun hf=>hf
  |succ n ih=>
    intro f hf
    exact actual_lineMax_singleton_measurable (ih _ hf) (u 0)

theorem multiAxisStrong_monotone (n:ℕ)(u:Fin n→V):PositiveMonotone (multiAxisStrong n u):=by
  induction n with
  |zero=>exact fun h=>h
  |succ n ih=>exact fun h=>lineMax_monotone_data {u 0} (ih _ h)

theorem multiAxisStrong_multiplicative (n:ℕ)(u:Fin n→V):PositiveMultiplicative (multiAxisStrong n u):=by
  induction n with
  |zero=>intro f g hf hg a b ha hb hab x;exact le_rfl
  |succ n ih=>
    exact PositiveMultiplicative.compose (lineMax_multiplicative {u 0}) (ih _)
      (multiAxisStrong_measurable n _) (lineMax_monotone_data {u 0})

theorem multiAxisStrong_energy (n:ℕ)(u:Fin n→V){p:ℝ}(hp:1<p)(f:V→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ x,(multiAxisStrong n u f x)^p)≤(ENNReal.ofReal ((realStrongC p)^p))^n*(∫⁻ x,f x^p):=by
  induction n with
  |zero=>simp [multiAxisStrong]
  |succ n ih=>
    let g:=multiAxisStrong n (fun i:Fin n=>u i.succ) f
    have hg:Measurable g:=multiAxisStrong_measurable n _ hf
    have H:=kernelAxisStrong hp (u 0) hg
    have H0:=ih (fun i:Fin n=>u i.succ)
    change (∫⁻ x,lineMax {u 0} g x^p)≤_
    exact H.trans ((mul_le_mul_right H0 _).trans_eq (by rw [pow_succ];ac_rfl))

theorem productAxisAverage_le_multiAxisStrong (n:ℕ)(u:Fin n→V)(r:Fin n→PosRadius)
    (f:V→ℝ≥0∞)(hf:Measurable f)(x:V):
    productAxisAverage u r f x ≤ multiAxisStrong n u f x:=by
  induction n generalizing x with
  |zero=>unfold productAxisAverage multiAxisStrong;simp
  |succ n ih=>
    rw [productAxisAverage_succ u r f hf]
    refine (dyadicProbability_axisConv_le_max (r 0) (u 0) _ x).trans ?_
    have h:=ih (fun i:Fin n=>u i.succ) (fun i:Fin n=>r i.succ)
    exact lineMax_monotone_data {u 0} h x

def coordinateStrong (d:ℕ):(EVec d→ℝ≥0∞)→EVec d→ℝ≥0∞:=
  multiAxisStrong d (fun i=> -EuclideanSpace.single i (1:ℝ))

theorem coordinateStrong_measurable (d:ℕ):PositiveMeasurable (coordinateStrong d):=multiAxisStrong_measurable d _
theorem coordinateStrong_monotone (d:ℕ):PositiveMonotone (coordinateStrong d):=multiAxisStrong_monotone d _
theorem coordinateStrong_multiplicative (d:ℕ):PositiveMultiplicative (coordinateStrong d):=multiAxisStrong_multiplicative d _

def coordinateEnergyC (d:ℕ)(p:ℝ):ℝ≥0∞:=(ENNReal.ofReal ((realStrongC p)^p))^d

theorem coordinateStrong_energy (d:ℕ){p:ℝ}(hp:1<p)(f:EVec d→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ x,coordinateStrong d f x^p)≤ coordinateEnergyC d p*(∫⁻ x,f x^p):=
  multiAxisStrong_energy d _ hp f hf

theorem productAxisAverage_le_coordinateStrong (d:ℕ)(r:Fin d→PosRadius)(f:EVec d→ℝ≥0∞)(hf:Measurable f)(x:EVec d):
    productAxisAverage (fun i=> -EuclideanSpace.single i (1:ℝ)) r f x ≤ coordinateStrong d f x:=
  productAxisAverage_le_multiAxisStrong d _ r f hf x

/-- The same norm constant works on the entire measurable representative
class as well as all measurable functions; every axis stage is actual. -/
theorem multiAxisStrong_ae (n:ℕ)(u:Fin n→V){f g:V→ℝ≥0∞}(hfg:f=ᵐ[volume]g):
    multiAxisStrong n u f=ᵐ[volume]multiAxisStrong n u g:=by
  induction n with
  |zero=>exact hfg
  |succ n ih=>exact actual_single_axis_ae_invariant volume _ (ih _)

theorem coordinateStrong_strongEnergy (d:ℕ){p:ℝ}(hp:1<p):
    StrongEnergy (coordinateStrong d) volume p ((realStrongC p)^d):=by
  intro f hf hfE
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  have hfg:coordinateStrong d f=ᵐ[volume]coordinateStrong d g:=multiAxisStrong_ae _ _ hf.ae_eq_mk
  refine ⟨(coordinateStrong_measurable d hg).aemeasurable.congr hfg.symm,?_⟩
  have hE1:(∫⁻ x,coordinateStrong d f x^p)=(∫⁻ x,coordinateStrong d g x^p):=lintegral_congr_ae (hfg.fun_comp (fun x=>x^p))
  have hE2:(∫⁻ x,f x^p)=(∫⁻ x,g x^p):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun x=>x^p))
  rw [hE1,hE2]
  have hC:ENNReal.ofReal (((realStrongC p)^d)^p)=coordinateEnergyC d p:=by
    unfold coordinateEnergyC
    rw [←ENNReal.ofReal_pow (Real.rpow_nonneg (realStrongC_nonneg p hp) _)]
    congr 1
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (realStrongC_nonneg p hp),
      ←Real.rpow_mul (realStrongC_nonneg p hp),mul_comm (d:ℝ)]
  rw [hC]
  exact coordinateStrong_energy d hp g hg
end
end Directional

end

/-! ## Directional.ActualDirectionalSequence -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

def AllLineEnergy (S:Set (EVec d))(p:ℝ)(B:ℝ≥0∞):Prop:=
  ∀ f:EVec d→ℝ≥0∞,Measurable f→(∫⁻ x,lineMax S f x^p)≤ B*(∫⁻ x,f x^p)

theorem allLineEnergy_of_strong (S:Set (EVec d)){p C:ℝ}(hp:1<p)(hC:1≤ C)
    (h:StrongEnergy (lineMax S) volume p C):
    AllLineEnergy S p (ENNReal.ofReal (C^p)):=by
  intro f hf
  by_cases ht:(∫⁻ x,f x^p)=⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne']
    exact le_top
  exact (h f hf.aemeasurable ht).2

/-- Crude actual finite-family strong energy, giving a finite initial
norm for the nonlinear bootstrap, independent of any localization. -/
theorem actual_finite_line_energy (S:Finset (EVec d)){p:ℝ}(hp:1<p):
    AllLineEnergy (↑S:Set (EVec d)) p ((S.card:ℝ≥0∞)*ENNReal.ofReal ((realStrongC p)^p)):=by
  classical
  intro f hf
  let F:↑S→(EVec d→ℝ≥0∞)→EVec d→ℝ≥0∞:=fun u=>lineMax {u.val}
  let g:↑S→EVec d→ℝ≥0∞:=fun _=>f
  have hEq:lineMax (↑S:Set (EVec d)) f=seqSup F g:=by
    funext x
    exact lineMax_as_singletons _ _ _
  have h:=seqSup_energy_sum volume F (fun i=>lineMax_measurable_data (countable_singleton _))
    g (fun _=>hf) (by linarith:0<p) (ENNReal.ofReal ((realStrongC p)^p))
    (fun i=>kernelAxisStrong hp i.val hf)
  rw [hEq]
  refine h.trans_eq ?_
  simp only [g,Finset.sum_const,Fintype.card_coe,nsmul_eq_mul,lintegral_const_mul _ (hf.pow_const p)]
  simp only [Finset.card_univ,Fintype.card_coe]
  ac_rfl

def augmentedLine (S:Set (EVec d)) (f:EVec d→ℝ≥0∞)(x:EVec d):ℝ≥0∞:=
  lineMax S f x+coordinateStrong d f x

lemma augmentedLine_measurable (S:Set (EVec d))(hS:S.Countable):PositiveMeasurable (augmentedLine S):=
  fun hf=>(actual_lineMax_countable_measurable S hS hf).add (coordinateStrong_measurable d hf)
lemma augmentedLine_multiplicative (S:Set (EVec d)):PositiveMultiplicative (augmentedLine S):=
  PositiveMultiplicative.add (lineMax_multiplicative S) (coordinateStrong_multiplicative d)
lemma augmentedLine_monoAxes {S T:Set (EVec d)}(hST:S⊆T)(f:EVec d→ℝ≥0∞)(x:EVec d):
    augmentedLine S f x≤ augmentedLine T f x:=add_le_add_left (lineMax_mono hST f x) _

def augmentedEnergyC (d:ℕ)(p:ℝ)(B:ℝ≥0∞):ℝ≥0∞:=(2:ℝ≥0∞)^p*(B+coordinateEnergyC d p)

lemma ennreal_add_rpow_upper (x y:ℝ≥0∞){p:ℝ}(hp:0≤ p):
    (x+y)^p≤(2:ℝ≥0∞)^p*(x^p+y^p):=by
  rcases le_total x y with h|h
  · calc
      _≤(y+y)^p:=ENNReal.rpow_le_rpow (add_le_add_left h _) hp
      _=(2:ℝ≥0∞)^p*y^p:=by rw [←two_mul,ENNReal.mul_rpow_of_nonneg _ _ hp]
      _≤_:=mul_le_mul_right le_add_self _
  · calc
      _≤(x+x)^p:=ENNReal.rpow_le_rpow (add_le_add_right h _) hp
      _=(2:ℝ≥0∞)^p*x^p:=by rw [←two_mul,ENNReal.mul_rpow_of_nonneg _ _ hp]
      _≤_:=mul_le_mul_right le_self_add _

lemma augmentedLine_energy (S:Set (EVec d))(hS:S.Countable){p:ℝ}(hp:1<p)
    {B:ℝ≥0∞}(hB:AllLineEnergy S p B)(f:EVec d→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ x,augmentedLine S f x^p)≤ augmentedEnergyC d p B*(∫⁻ x,f x^p):=by
  have h1:=hB f hf
  have h2:=coordinateStrong_energy d hp f hf
  have hM:Measurable (fun x=>lineMax S f x^p):=(actual_lineMax_countable_measurable S hS hf).pow_const _
  have hG:Measurable (fun x=>coordinateStrong d f x^p):=(coordinateStrong_measurable d hf).pow_const _
  have H:∀ x,augmentedLine S f x^p≤(2:ℝ≥0∞)^p*(lineMax S f x^p+coordinateStrong d f x^p):=
    fun x=>ennreal_add_rpow_upper _ _ (by linarith)
  refine (lintegral_mono H).trans ?_
  rw [lintegral_const_mul _ (f:=fun x=>lineMax S f x^p+coordinateStrong d f x^p) (hM.add hG),lintegral_add_left hM]
  exact (mul_le_mul_right (add_le_add h1 h2) _).trans_eq (by unfold augmentedEnergyC;rw [←add_mul,←mul_assoc])

def directionalSequenceFactor (d:ℕ)(p:ℝ)(A B:ℝ≥0∞):ℝ≥0∞:=
  if 2≤ p then augmentedEnergyC d p B else (augmentedEnergyC d p B)^(p/2)*(augmentedEnergyC d p A)^(1-p/2)

/-- Actual source nonlinear sequence interpolation for every finite
index collection: each retained slice shares the same coordinate kernel
maximal operator and is dominated by the full finite directional family. -/
theorem actual_directional_sequence_bound {I:Type*}[Fintype I]
    (S:Set (EVec d))(hS:S.Countable)(sl:I→Set (EVec d))(hsl:∀ i,sl i⊆S)
    {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:AllLineEnergy S p A)(hB:∀ i,AllLineEnergy (sl i) p B)
    (g:I→EVec d→ℝ≥0∞)(hg:∀ i,Measurable (g i))(hgFin:∀ i x,g i x≠⊤):
    (∫⁻ x,(seqSup (fun i=>augmentedLine (sl i)) g x)^p) ≤ directionalSequenceFactor d p A B*(∫⁻ x,(seqSquare g x)^p):=by
  classical
  let T:=fun i=>augmentedLine (sl i)
  let U:=augmentedLine S
  have hc:∀ i,(sl i).Countable:=fun i=>hS.mono (hsl i)
  have hm:∀ i,PositiveMeasurable (T i):=fun i=>augmentedLine_measurable _ (hc i)
  have hmU:PositiveMeasurable U:=augmentedLine_measurable _ hS
  have hM:∀ i,PositiveMultiplicative (T i):=fun i=>augmentedLine_multiplicative _
  have hDom:∀ i f x,T i f x≤ U f x:=fun i f x=>augmentedLine_monoAxes (hsl i) f x
  have hAE:∀ f:EVec d→ℝ≥0∞,Measurable f→(∫⁻ x,U f x^p)≤ augmentedEnergyC d p A*(∫⁻ x,f x^p):=
    fun f hf=>augmentedLine_energy S hS hp hA f hf
  have hBE:∀ i (f:EVec d→ℝ≥0∞),Measurable f→(∫⁻ x,T i f x^p)≤ augmentedEnergyC d p B*(∫⁻ x,f x^p):=
    fun i f hf=>augmentedLine_energy _ (hc i) hp (hB i) f hf
  unfold directionalSequenceFactor
  split_ifs with h2
  · have H:=seqSup_energy_sum volume T hm g hg (by linarith:0<p) (augmentedEnergyC d p B) (fun i=>hBE i _ (hg i))
    exact H.trans (mul_le_mul_right (lintegral_mono (seqSquare_dominates_lp h2)) _)
  · exact positive_sequence_interpolation volume T U hm hmU hM hDom g hg hgFin hp (lt_of_not_ge h2)
      (augmentedEnergyC d p A) (augmentedEnergyC d p B) hAE hBE
end
end Directional

end

/-! ## Directional.CompactSchwartz -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Complex Real R324
open scoped ENNReal NNReal Topology Classical BigOperators ContDiff FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

/-- A genuinely compact smooth symbol is a Schwartz map, with every
weighted derivative bounded by compactness of its actual support. -/
def smoothCompactSchwartz (f:V → ℂ)(hs:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):SchwartzMap V ℂ where
  toFun:=f
  smooth':=hs
  decay':=by
    intro k n
    let G:V → ℝ:=fun x=> ‖x‖^k*‖iteratedFDeriv ℝ n f x‖
    have hG:Continuous G:=(continuous_norm.pow k).mul
      (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have hBound:BddAbove (G '' tsupport f):=(hc.image hG).bddAbove
    obtain ⟨C,hC⟩:=hBound
    refine ⟨max C 0,fun x=> ?_⟩
    by_cases hx:x∈tsupport f
    · exact (hC (mem_image_of_mem G hx)).trans (le_max_left _ _)
    · have hh:x∉Function.support (iteratedFDeriv ℝ n f):=
        fun h=> hx (support_iteratedFDeriv_subset n h)
      have hzero:iteratedFDeriv ℝ n f x=0:=Function.notMem_support.mp hh
      rw [hzero,norm_zero,mul_zero]
      exact le_max_right _ _

lemma smoothCompactSchwartz_apply (f:V → ℂ)(hs:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)(x:V):
    smoothCompactSchwartz f hs hc x=f x:=rfl

def schwartzNeg (V:Type*)[NormedAddCommGroup V][NormedSpace ℝ V]:V≃L[ℝ]V:=
  ContinuousLinearEquiv.neg ℝ

def schwartzInv (f:SchwartzMap V ℂ):SchwartzMap V ℂ:=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (schwartzNeg V) (actualSchwartzFourier f)
lemma schwartzInv_apply (f:SchwartzMap V ℂ)(x:V):schwartzInv f x=𝓕⁻ (f:V → ℂ) x:=by
  rw [schwartzInv,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  exact (Real.fourierInv_eq_fourier_neg _ _).symm
lemma schwartzInv_fourier (f:SchwartzMap V ℂ):𝓕 (schwartzInv f:V → ℂ)=f:=by
  have he:(schwartzInv f:V → ℂ)=𝓕⁻ (f:V → ℂ):=funext (schwartzInv_apply f)
  rw [he]
  exact f.continuous.fourier_fourierInv_eq f.integrable (schwartz_fourier_integrable f)

/-- Uniform polynomial decay of a Schwartz kernel, including at the origin. -/
theorem schwartz_one_add_decay (f:SchwartzMap V ℂ)(k:ℕ):
    ∃C:ℝ,0 < C∧∀x,‖f x‖*(1+‖x‖)^k ≤ C:=by
  obtain ⟨A,hA,hAB⟩:=f.decay 0 0
  obtain ⟨B,hB,hBD⟩:=f.decay k 0
  refine ⟨(2:ℝ)^k*(A+B),by positivity,fun x=> ?_⟩
  have h1:‖f x‖ ≤ A:=by simpa using hAB x
  have h2:‖x‖^k*‖f x‖ ≤ B:=by simpa using hBD x
  by_cases h:‖x‖ ≤ 1
  · have hP:(1+‖x‖)^k ≤ (2:ℝ)^k:=pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ A*(2:ℝ)^k:=mul_le_mul h1 hP (by positivity) hA.le
      _ ≤ _:=by nlinarith [pow_nonneg (by norm_num:0 ≤ (2:ℝ)) k]
  · have hP:(1+‖x‖)^k ≤ (2*‖x‖)^k:=pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ ‖f x‖*(2*‖x‖)^k:=mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _=(2:ℝ)^k*(‖x‖^k*‖f x‖):=by rw [mul_pow];ring
      _ ≤ (2:ℝ)^k*B:=mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _:=by gcongr;linarith

def dyadicBump:ContDiffBump (0:ℝ):=⟨1,2,by norm_num,by norm_num⟩
lemma dyadicBump_one {x:ℝ}(hx:|x| ≤ 1):dyadicBump x=1:=by
  exact dyadicBump.one_of_mem_closedBall (by simpa [dyadicBump,Metric.mem_closedBall,Real.dist_eq] using hx)
lemma dyadicBump_zero {x:ℝ}(hx:2 ≤ |x|):dyadicBump x=0:=by
  exact dyadicBump.zero_of_le_dist (by simpa [dyadicBump,Real.dist_eq] using hx)

def dyadicCutoff (x:ℝ):ℂ:=(dyadicBump x:ℂ)-(dyadicBump (2*x):ℂ)
lemma dyadicCutoff_smooth:ContDiff ℝ ∞ dyadicCutoff:=by
  unfold dyadicCutoff
  have h:ContDiff ℝ ∞ (fun x:ℝ=>(dyadicBump x:ℂ)):=Complex.ofRealCLM.contDiff.comp dyadicBump.contDiff
  exact h.sub (h.comp ((contDiff_const (c:=(2:ℝ))).mul contDiff_id))
lemma dyadicCutoff_zero_small {x:ℝ}(hx:|x| ≤ 1/2):dyadicCutoff x=0:=by
  have h2:|2*x| ≤ 1:=by rw [abs_mul,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))];linarith
  have h1:|x|≤1:=by linarith
  simp [dyadicCutoff,dyadicBump_one h1,dyadicBump_one h2]
lemma dyadicCutoff_zero_large {x:ℝ}(hx:2 ≤ |x|):dyadicCutoff x=0:=by
  have h2:2 ≤ |2*x|:=by rw [abs_mul,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))];linarith
  simp [dyadicCutoff,dyadicBump_zero hx,dyadicBump_zero h2]
lemma dyadicCutoff_compact:HasCompactSupport dyadicCutoff:=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
  intro x hx
  by_contra hh
  have h:2 < |x|:=lt_of_not_ge (fun H=>hh (abs_le.mp H))
  exact hx (dyadicCutoff_zero_large h.le)

/-- Smooth annular cutoff, exactly telescoping on every finite dyadic interval. -/
lemma dyadicCutoff_telescope (a:ℤ)(N:ℕ)(x:ℝ):
    (∑j∈Finset.range N,dyadicCutoff ((2:ℝ)^(a+(j:ℤ))*x))=
      (dyadicBump ((2:ℝ)^a*x):ℂ)-(dyadicBump ((2:ℝ)^(a+(N:ℤ))*x):ℂ):=by
  let g:ℕ → ℂ:=fun j=> (dyadicBump ((2:ℝ)^(a+(j:ℤ))*x):ℂ)
  have he:∀j:ℕ,dyadicCutoff ((2:ℝ)^(a+(j:ℤ))*x)=g j-g (j+1):=by
    intro j
    unfold dyadicCutoff g
    have h:2*((2:ℝ)^(a+(j:ℤ))*x)=(2:ℝ)^(a+((j+1:ℕ):ℤ))*x:=by
      rw [Nat.cast_add,Nat.cast_one,←add_assoc,zpow_add₀ (by norm_num:(2:ℝ)≠0) (a+(j:ℤ)) 1,zpow_one]
      ring
    rw [h]
  simp_rw [he]
  induction N with
  | zero => simp [g]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold g
    ring

end
end Directional

end

/-! ## Directional.SchwartzAxisConvolution -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

def axisSchwartzConv (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ)(f:V → ℂ):V → ℂ:=
  shiftConvolution volume (K:ℝ → ℂ) (fun s:ℝ=> (r.val*s)•u) f
lemma axisSchwartzConv_apply (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ)(f:V → ℂ)(x:V):
    axisSchwartzConv r u K f x=∫s:ℝ,K s*f (x-(r.val*s)•u):=rfl
lemma axisSchwartzConv_measurable (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}(hf:Measurable f):
    Measurable (axisSchwartzConv r u K f):=by
  have hm:Measurable (fun z:V×ℝ=> K z.2*f (z.1-(r.val*z.2)•u)):=
    (K.continuous.measurable.comp measurable_snd).mul (hf.comp (measurable_fst.sub
      ((measurable_snd.const_mul r.val).smul_const u)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
lemma axisSchwartzConv_integrable (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}
    (hf:Measurable f)(hi:Integrable f):Integrable (axisSchwartzConv r u K f):=
  shiftConvolution_integrable _ K.continuous.measurable K.integrable ((measurable_id.const_mul r.val).smul_const u) hf hi
lemma axisSchwartzConv_continuous (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}
    (hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (axisSchwartzConv r u K f):=
  shiftConvolution_continuous _ K.integrable ((measurable_id.const_mul r.val).smul_const u) hf hM
lemma axisSchwartzConv_bound (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}
    (hf:Measurable f){M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:V):
    ‖axisSchwartzConv r u K f x‖ ≤ M*(∫s:ℝ,‖K s‖):=
  shiftConvolution_bound _ K _ f K.integrable ((measurable_id.const_mul r.val).smul_const u) hf hM x
lemma axisSchwartzConv_fourier (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}
    (hf:Measurable f)(hi:Integrable f)(ξ:V):
    𝓕 (axisSchwartzConv r u K f) ξ=𝓕 (K:ℝ → ℂ) (r.val*⟪u,ξ⟫)*𝓕 f ξ:=by
  unfold axisSchwartzConv
  have h:=actual_shiftConvolution_fourier (ν:=volume) (h:=K) (z:=fun s:ℝ=> (r.val*s)•u)
    K.continuous.measurable K.integrable ((measurable_id.const_mul r.val).smul_const u) hf hi ξ
  rw [h]
  congr 1
  unfold shiftMultiplier
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with s
  rw [real_inner_smul_left,smul_eq_mul,mul_comm (K s)]
  congr 2
  push_cast
  ring

/-- A Schwartz kernel at arbitrary positive physical scale is dominated
by the actual dyadic interval probability mixture. -/
theorem axisSchwartzConv_majorant (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){C:ℝ}
    (hC:0 ≤ C)(hK:∀s,‖K s‖*(1+|s|)^2 ≤ C)
    {f:V → ℂ}(hf:Measurable f)(x:V):
    ENNReal.ofReal ‖axisSchwartzConv r u K f x‖ ≤ 
      (ENNReal.ofReal C*16)*positiveAxisConv (dyadicProbability r) u (fun x=> ENNReal.ofReal ‖f x‖) x:=by
  let F:=fun y=> ENNReal.ofReal ‖f y‖
  let h:=fun s:ℝ=> F (x-(r.val*s)•u)
  have hmF:Measurable F:=hf.norm.ennreal_ofReal
  have hmH:Measurable h:=hmF.comp (measurable_const.sub ((measurable_id.const_mul r.val).smul_const u))
  rw [axisSchwartzConv_apply,ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hPt:∀s:ℝ,‖K s*f (x-(r.val*s)•u)‖ₑ ≤ ENNReal.ofReal C*(polynomialProfile s*h s):=by
    intro s
    rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _),←mul_assoc]
    apply mul_le_mul_left
    unfold polynomialProfile
    rw [←ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    rw [←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).2 (hK s)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (f:=fun s=>polynomialProfile s*h s) (polynomialProfile_measurable.mul hmH)]
  refine (mul_le_mul_right (polynomialProfile_lintegral hmH) _).trans_eq ?_
  rw [←mul_assoc]
  congr 1
  unfold h
  have hm:Measurable (fun s:ℝ=> F (x-s•u)):=hmF.comp (measurable_const.sub (measurable_id.smul_const u))
  have hScale:=lintegral_map (μ:=dyadicProbability unitRadius) hm (show Measurable (fun s:ℝ=> r.val*s) from measurable_const.mul measurable_id)
  rw [dyadicProbability_scale r] at hScale
  rw [←hScale]
  unfold positiveAxisConv
  conv_lhs=> rw [←dyadicProbability_symm r]
  rw [lintegral_map hm measurable_neg]
  simp_rw [neg_smul,sub_neg_eq_add]
  rfl

/-- Independent widths and independent kernels with one common normalized
Schwartz envelope are paid by the actual positive vector family. -/
theorem axisSchwartzConv_vector {I:Type*}[Fintype I](r:I → PosRadius)(u:V)
    (K:I → SchwartzMap ℝ ℂ){C:ℝ}(hC:0 ≤ C)(hK:∀i s,‖K i s‖*(1+|s|)^2 ≤ C)
    (f:I → V → ℂ)(hf:∀i,Measurable (f i)){M:ℝ}(hM:∀i x,‖f i x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑i,ENNReal.ofReal (‖axisSchwartzConv (r i) u (K i) (f i) x‖^2))^(p/2)) ≤ 
      (ENNReal.ofReal C*16)^p*(dyadicAxisFamily u r).vectorC p*
      (∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2)):=by
  let P:=dyadicAxisFamily u r
  let g:=fun i (x:V)=> ENNReal.ofReal ‖f i x‖
  let A:=ENNReal.ofReal C*16
  have hg:∀i,Measurable (g i):=fun i=> (hf i).norm.ennreal_ofReal
  have hG:∀i x,g i x ≤ ENNReal.ofReal M:=fun i x=> ENNReal.ofReal_le_ofReal (hM i x)
  have h:=P.vector_all_p g hg hG ENNReal.ofReal_ne_top hp
  have hPt:∀x,(∑i,ENNReal.ofReal (‖axisSchwartzConv (r i) u (K i) (f i) x‖^2))^(p/2) ≤ 
      A^p*(genericVectorSq (fun i=> P.T i (g i)) x)^(p/2):=by
    intro x
    have hPay:∀i,ENNReal.ofReal (‖axisSchwartzConv (r i) u (K i) (f i) x‖^2) ≤ A^2*(P.T i (g i) x)^2:=by
      intro i
      rw [ENNReal.ofReal_pow (norm_nonneg _),←mul_pow]
      exact pow_le_pow_left' (axisSchwartzConv_majorant (r i) u (K i) hC (hK i) (hf i) x) _
    have hS:∑i,ENNReal.ofReal (‖axisSchwartzConv (r i) u (K i) (f i) x‖^2) ≤ A^2*genericVectorSq (fun i=> P.T i (g i)) x:=by
      unfold genericVectorSq
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=> hPay i)
    refine (ENNReal.rpow_le_rpow hS (by positivity:0 ≤ p/2)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
      show (2:ℕ)*(p/2)=p by push_cast;ring]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((genericVectorSq_measurable (fun i=> P.measurable_T i (hg i))).pow_const _)]
  refine (mul_le_mul_right h _).trans_eq ?_
  unfold A g genericVectorSq
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
  ring

end
end Directional

end

/-! ## Directional.LineMajorant -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000

def majorantBump:ContDiffBump (0:ℝ):=⟨1/32,1/16,by norm_num,by norm_num⟩
def majorantBeta:SchwartzMap ℝ ℂ:=smoothCompactSchwartz (fun x=>(majorantBump x:ℂ))
  (Complex.ofRealCLM.contDiff.comp majorantBump.contDiff) (by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1/16:ℝ)) (b:=1/16))
    intro x hx
    by_contra H
    have h:1/16≤|x|:=by exact le_of_lt (lt_of_not_ge (fun h=>H ⟨by linarith [(abs_le.mp h).1],(abs_le.mp h).2⟩))
    exact hx (by simp [majorantBump.zero_of_le_dist (show majorantBump.rOut≤ dist x 0 by simpa [majorantBump,Real.dist_eq] using h)]))
def majorantMass:ℝ:=∫x:ℝ,majorantBump x
lemma majorantMass_pos : (0:ℝ) < majorantMass := by
  have hi:Integrable (majorantBump:ℝ→ℝ):=majorantBump.continuous.integrable_of_hasCompactSupport majorantBump.hasCompactSupport
  rw [majorantMass]
  exact integral_pos_of_integrable_nonneg_nonzero (x:=0) majorantBump.continuous hi (fun _=>majorantBump.nonneg) (by rw [majorantBump.one_of_mem_closedBall (by simp [majorantBump])];norm_num)
lemma majorantBeta_even (x:ℝ):majorantBeta (-x)=majorantBeta x:=by
  change (majorantBump (-x):ℂ)=majorantBump x
  congr 1
  exact majorantBump.neg x
def majorantK:SchwartzMap ℝ ℂ:=schwartzInv majorantBeta
lemma majorantK_fourier (x:ℝ):majorantK x=𝓕 (majorantBeta:ℝ→ℂ) x:=by
  rw [majorantK,schwartzInv_apply,Real.fourierInv_eq_fourier_comp_neg]
  have he : (fun y:ℝ=>majorantBeta (-y)) = (majorantBeta:ℝ→ℂ) := funext majorantBeta_even
  rw [he]
lemma majorantK_real (x:ℝ):conj (majorantK x)=majorantK x:=by
  have h:=fourier_conj_inverse (majorantBeta:ℝ→ℂ) x
  have he:(fun y=>conj (majorantBeta y))=(majorantBeta:ℝ→ℂ):=by
    funext y
    change conj (majorantBump y:ℂ)=_
    simp only [Complex.conj_ofReal]
    rfl
  rw [he,←schwartzInv_apply,←majorantK,←majorantK_fourier] at h
  exact h.symm

lemma majorantK_lower {x:ℝ}(hx:|x|≤1):majorantMass/2≤(majorantK x).re:=by
  rw [majorantK_fourier,Real.fourier_eq']
  have hI:Integrable (fun y:ℝ=>cexp (↑(-2*π*(x*y))*I)*majorantBeta y):=by
    apply majorantBeta.integrable.bdd_mul_uniform
    · exact (by fun_prop:Continuous (fun y:ℝ=>cexp (↑(-2*π*(x*y))*I))).aestronglyMeasurable
    · exact ⟨1,fun y=>by rw [Complex.norm_exp];simp⟩
  simp only [RCLike.inner_apply,conj_trivial,smul_eq_mul] at *
  change majorantMass/2 ≤ (∫y:ℝ,cexp (↑(-2*π*(x*y))*I)*majorantBeta y).re
  change majorantMass/2 ≤ RCLike.re (∫y:ℝ,cexp (↑(-2*π*(x*y))*I)*majorantBeta y)
  rw [←integral_re hI]
  have hi:Integrable (fun y:ℝ=>majorantBump y/2):=
    (majorantBump.continuous.integrable_of_hasCompactSupport majorantBump.hasCompactSupport).div_const 2
  rw [majorantMass,←integral_div]
  apply integral_mono hi ((Complex.reCLM.integrable_comp hI))
  intro y
  change majorantBump y/2 ≤ (cexp (↑(-2*π*(x*y))*I)*(majorantBump y:ℂ)).re
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,sub_zero,add_zero,Real.exp_zero,one_mul]
  by_cases hy:1/16≤|y|
  · have hZ:majorantBump y=0:=majorantBump.zero_of_le_dist (by simpa [majorantBump,Real.dist_eq] using hy)
    simp [hZ]
  have hP:|-2*π*(x*y)|≤1:=by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg Real.pi_pos.le]
    norm_num
    have hY:|y|≤1/16:=le_of_not_ge hy
    have hYX:|y| * |x|≤1/16:=by
      nlinarith [mul_le_mul hY hx (abs_nonneg _) (by norm_num:0≤(1/16:ℝ))]
    nlinarith [Real.pi_lt_four,Real.pi_pos,mul_le_mul_of_nonneg_left hYX Real.pi_pos.le]
  have hcos:1/2≤ Real.cos (-2*π*(x*y)):=by
    have H:=Real.one_sub_sq_div_two_le_cos (x:=-2*π*(x*y))
    have hSq:(-2*π*(x*y))^2≤1:=by nlinarith [(abs_le.mp hP).1,(abs_le.mp hP).2,sq_nonneg ((-2*π*(x*y))+1),sq_nonneg ((-2*π*(x*y))-1)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcos (majorantBump.nonneg (x:=y))]

def schwartzTemperate (f:SchwartzMap ℝ ℂ):Function.HasTemperateGrowth f:=by
  refine ⟨f.smooth',fun m=>?_⟩
  obtain ⟨C,hC,hD⟩:=f.decay 0 m
  refine ⟨0,C,?_⟩
  intro x
  simpa using hD x

def lineMajorant:SchwartzMap ℝ ℂ:=
  ((2/majorantMass:ℝ)^2:ℂ) • (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (schwartzTemperate majorantK) majorantK)
lemma lineMajorant_apply (x:ℝ):lineMajorant x=((2/majorantMass:ℝ)^2:ℂ)*(majorantK x)^2:=by
  change ((2/majorantMass:ℝ)^2:ℂ)*(majorantK x*majorantK x)=_
  ring
lemma lineMajorant_real_nonneg (x:ℝ):lineMajorant x=((lineMajorant x).re:ℂ)∧0≤(lineMajorant x).re:=by
  have h:=congrArg Complex.im (majorantK_real x)
  have hIm:(majorantK x).im=0:=by simp only [Complex.conj_im] at h;linarith
  have he:majorantK x=((majorantK x).re:ℂ):=by apply Complex.ext <;> simp [hIm]
  rw [lineMajorant_apply,he]
  have H:((2/majorantMass:ℝ)^2:ℂ)*(↑(majorantK x).re:ℂ)^2=(((2/majorantMass)^2*((majorantK x).re)^2:ℝ):ℂ):=by push_cast;ring
  rw [H,Complex.ofReal_re]
  exact ⟨rfl,mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩
lemma lineMajorant_ge_one {x:ℝ}(hx:|x|≤1):1≤(lineMajorant x).re:=by
  have h:=majorantK_lower hx
  have hIm:(majorantK x).im=0:=by
    have h:=congrArg Complex.im (majorantK_real x)
    simp only [Complex.conj_im] at h
    linarith
  have he:majorantK x=((majorantK x).re:ℂ):=by apply Complex.ext <;> simp [hIm]
  rw [lineMajorant_apply,he]
  have H0:((2/majorantMass:ℝ)^2:ℂ)*(↑(majorantK x).re:ℂ)^2=(((2/majorantMass)^2*((majorantK x).re)^2:ℝ):ℂ):=by push_cast;ring
  rw [H0,Complex.ofReal_re,←mul_pow]
  have H:1≤(2/majorantMass)*(majorantK x).re:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ majorantMass_pos,one_mul]
    linarith
  exact one_le_pow₀ H
end
end Directional

end

/-! ## Directional.DyadicCancellation -/

@[expose] public section
namespace Directional
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-- The real cancellation gate, without any assumption on relative coordinate sizes. -/
theorem dyadic_cancel_opposite {d:ℕ} (hd:0 < d) (z:Fin d→ℝ) (M:ℝ)
    (hM:2 < M)(hmax:∀j,|z j| ≤ M)(hi:∃i,|z i|=M)
    (hs:|∑j,z j| ≤ 1) :
    ∃i j:Fin d,i≠j ∧ |z i|=M ∧ z i*z j < 0 ∧ M/(2*d:ℝ) < |z j|:=by
  classical
  obtain ⟨i,hi⟩:=hi
  have hdR:0 < (d:ℝ):=by exact_mod_cast hd
  have hfrac:0 < M/(2*d:ℝ):=by positivity
  have hann:|z i|=M:=hi
  have hsum:-(1:ℝ) ≤ ∑j,z j ∧ ∑j,z j ≤ 1:=abs_le.mp hs
  have hrem:∑j ∈ univ.erase i,z j + z i=∑j,z j:=sum_erase_add _ _ (mem_univ _)
  by_cases hp:0 ≤ z i
  · have hiM:z i=M:=by simpa only [abs_of_nonneg hp] using hi
    by_contra h
    push_neg at h
    have hother:∀j:Fin d, j≠i→ -(M/(2*d:ℝ)) ≤ z j:=by
      intro j hj
      by_contra hj'
      push_neg at hj'
      have hjneg:z j < 0:=by linarith
      have hprod:z i*z j < 0:=mul_neg_of_pos_of_neg (by linarith) hjneg
      have hmag:M/(2*d:ℝ) < |z j|:=by rw [abs_of_neg hjneg];linarith
      exact (not_le_of_gt hmag) (h i j hj.symm hi hprod)
    have hcard:(univ.erase i:Finset (Fin d)).card ≤ d:=by simpa using card_le_card (erase_subset i univ)
    have hslo:∑j∈univ.erase i,(-(M/(2*d:ℝ))) ≤ ∑j∈univ.erase i,z j:=
      sum_le_sum (fun j hj=> hother j (mem_erase.mp hj).1)
    rw [sum_const,nsmul_eq_mul] at hslo
    have hcardR:((univ.erase i:Finset (Fin d)).card:ℝ) ≤ d:=by exact_mod_cast hcard
    have hlow:-(M/2) ≤ (∑j∈univ.erase i,z j):=by
      have hmul:=mul_le_mul_of_nonpos_right hcardR (show -(M/(2*d:ℝ)) ≤ 0 by linarith)
      have he:(d:ℝ)*(-(M/(2*d:ℝ)))= -(M/2):=by field_simp [hdR.ne'] <;> ring
      rw [he] at hmul
      exact hmul.trans hslo
    linarith [hsum.2]
  · have hiM:z i= -M:=by rw [abs_of_neg (lt_of_not_ge hp)] at hi;linarith
    by_contra h
    push_neg at h
    have hother:∀j:Fin d,j≠i→ z j ≤ M/(2*d:ℝ):=by
      intro j hj
      by_contra hj'
      push_neg at hj'
      have hjpos:0 < z j:=hfrac.trans hj'
      have hprod:z i*z j < 0:=mul_neg_of_neg_of_pos (by linarith) hjpos
      have hmag:M/(2*d:ℝ) < |z j|:=by rwa [abs_of_pos hjpos]
      exact (not_le_of_gt hmag) (h i j hj.symm hi hprod)
    have hcard:(univ.erase i:Finset (Fin d)).card ≤ d:=by simpa using card_le_card (erase_subset i univ)
    have hshi:∑j∈univ.erase i,z j ≤ ∑j∈univ.erase i,M/(2*d:ℝ):=
      sum_le_sum (fun j hj=> hother j (mem_erase.mp hj).1)
    rw [sum_const,nsmul_eq_mul] at hshi
    have hcardR:((univ.erase i:Finset (Fin d)).card:ℝ) ≤ d:=by exact_mod_cast hcard
    have hhigh:(∑j∈univ.erase i,z j) ≤ M/2:=by
      have hmul:=mul_le_mul_of_nonneg_right hcardR hfrac.le
      have he:(d:ℝ)*(M/(2*d:ℝ))=M/2:=by field_simp [hdR.ne'] <;> ring
      rw [he] at hmul
      exact hshi.trans hmul
    linarith [hsum.1]

lemma negative_div_eq_abs_ratio {a b:ℝ}(h:a*b < 0):
    -a/b=|a|/|b|:=by
  rcases mul_neg_iff.mp h with h|h
  · rw [abs_of_pos h.1,abs_of_neg h.2,div_neg,neg_div]
  · rw [abs_of_neg h.1,abs_of_pos h.2]

/-- Ordered detecting pair in the exact ratio window of source §6. -/
theorem dyadic_cancel_pair {d:ℕ}(hd:0 < d)(z:Fin d→ℝ)(M:ℝ)
    (hM:2 < M)(hmax:∀j,|z j| ≤ M)(hi:∃i,|z i|=M)
    (hs:|∑j,z j| ≤ 1):
    ∃i j:Fin d,i < j ∧ z j≠0 ∧ 1/(2*d:ℝ) ≤  -z i/z j ∧ -z i/z j ≤ 2*d:=by
  obtain ⟨i,j,hne,hiM,hopp,hjM⟩:=dyadic_cancel_opposite hd z M hM hmax hi hs
  have hdR:0 < (d:ℝ):=by exact_mod_cast hd
  have hfrac:0 < M/(2*d:ℝ):=by positivity
  have hia:0 < |z i|:=by rw [hiM];linarith
  have hja:0 < |z j|:=hfrac.trans hjM
  have hia':M/(2*d:ℝ) ≤ |z i|:=by
    rw [hiM,div_le_iff₀ (by positivity:0 < (2*d:ℝ))]
    have hd1:1 ≤ (d:ℝ):=by exact_mod_cast hd
    nlinarith
  have hratio {a b:ℝ}(hneg:a*b < 0)
      (ha:M/(2*d:ℝ) ≤ |a|)(hb:M/(2*d:ℝ) ≤ |b|)
      (haM:|a| ≤ M)(hbM:|b| ≤ M):
      b≠0 ∧ 1/(2*d:ℝ) ≤  -a/b ∧ -a/b ≤ 2*d:=by
    have hbp:0 < |b|:=hfrac.trans_le hb
    refine ⟨abs_pos.mp hbp,?_,?_⟩
    rw [negative_div_eq_abs_ratio hneg,le_div_iff₀ hbp]
    calc
      1/(2*d:ℝ)*|b| ≤ 1/(2*d:ℝ)*M:=mul_le_mul_of_nonneg_left hbM (by positivity)
      _=M/(2*d:ℝ):=by ring
      _ ≤ |a|:=ha
    rw [negative_div_eq_abs_ratio hneg,div_le_iff₀ hbp]
    have H: M ≤ |b| * (2*d:ℝ):=(div_le_iff₀ (by positivity:0 < (2*d:ℝ))).mp hb
    rw [mul_comm] at H
    exact haM.trans H
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact ⟨i,j,hij,hratio hopp hia' hjM.le (hmax i) (hmax j)⟩
  · rw [mul_comm] at hopp
    exact ⟨j,i,hji,hratio hopp hjM.le hia' (hmax j) (hmax i)⟩

/-- The physical ratio and the dyadic coordinate ratio have only a factor-two discrepancy. -/
theorem dyadic_coordinate_ratio {d:ℕ}(hd:0 < d){w₁ w₂ t ξ₁ ξ₂:ℝ}{l:ℤ}
    (hw₁:0 < w₁)(hw₂:0 < w₂)(ht:0 < t)(hξ₂:ξ₂≠0)
    (hl: (2:ℝ)^l  <  w₂/w₁ ∧ w₂/w₁  ≤  (2:ℝ)^(l+1))
    (h:1/(2*d:ℝ) ≤  -(t*w₁*ξ₁)/(t*w₂*ξ₂) ∧ -(t*w₁*ξ₁)/(t*w₂*ξ₂) ≤ 2*d):
    1/(2*d:ℝ) ≤  (2:ℝ)^(-l)*(-ξ₁/ξ₂) ∧ (2:ℝ)^(-l)*(-ξ₁/ξ₂) ≤ 4*d:=by
  have hdR:0 < (d:ℝ):=by exact_mod_cast hd
  let r:ℝ:=-(t*w₁*ξ₁)/(t*w₂*ξ₂)
  let q:ℝ:=(2:ℝ)^(-l)*(w₂/w₁)
  have hr:0 ≤ r:=by exact (by positivity:0 ≤ 1/(2*d:ℝ)).trans h.1
  have hq1:1 ≤ q:=by
    have hlp:0 < (2:ℝ)^l:=by positivity
    dsimp [q]
    rw [zpow_neg,inv_mul_eq_div,le_div_iff₀ hlp,one_mul]
    exact hl.1.le
  have hq2:q ≤ 2:=by
    have hlp:0 < (2:ℝ)^l:=by positivity
    dsimp [q]
    rw [zpow_neg,inv_mul_eq_div,div_le_iff₀ hlp]
    have H:=hl.2
    rw [zpow_add₀ (by norm_num: (2:ℝ)≠0),zpow_one,mul_comm] at H
    exact H
  have he:r*q=(2:ℝ)^(-l)*(-ξ₁/ξ₂):=by
    dsimp [r,q]
    field_simp [ht.ne',hw₁.ne',hw₂.ne',hξ₂] <;> ring
  rw [←he]
  constructor
  · exact h.1.trans (le_mul_of_one_le_right hr hq1)
  · calc
      r*q ≤ (2*d:ℝ)*2:=mul_le_mul h.2 hq2 (show 0 ≤ q by linarith) (by positivity)
      _=4*d:=by ring

end
end Directional

end

/-! ## Directional.RatioShapes -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 2100000

abbrev CoordinatePair (d:ℕ):={s:Fin d×Fin d//s.1 < s.2}
def ratioLower (d:ℕ):ℝ:=1/(4*d)
def ratioInnerLower (d:ℕ):ℝ:=1/(2*d)
def ratioInnerUpper (d:ℕ):ℝ:=4*d
def ratioUpper (d:ℕ):ℝ:=8*d
def ratioCenter (d:ℕ):ℝ:=(ratioInnerLower d+ratioInnerUpper d)/2
def ratioInRadius (d:ℕ):ℝ:=(ratioInnerUpper d-ratioInnerLower d)/2
def ratioOutRadius (d:ℕ):ℝ:=ratioCenter d-ratioLower d
lemma ratioInRadius_pos {d:ℕ}(hd:0 < d):0 < ratioInRadius d:=by
  have h:1 ≤ (d:ℝ):=by exact_mod_cast hd
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  unfold ratioInRadius ratioInnerUpper ratioInnerLower
  have H:1/(2*(d:ℝ)) ≤ 1/2:=by
    rw [div_le_iff₀ (by positivity:0 < 2*(d:ℝ))]
    linarith
  linarith
lemma ratioIn_lt_out {d:ℕ}(hd:0 < d):ratioInRadius d < ratioOutRadius d:=by
  unfold ratioInRadius ratioOutRadius ratioCenter
  have h:ratioLower d < ratioInnerLower d:=by
    unfold ratioLower ratioInnerLower
    have hp:0<(d:ℝ):=by exact_mod_cast hd
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  linarith
def ratioBump {d:ℕ}(hd:0 < d):ContDiffBump (ratioCenter d):=
  ⟨ratioInRadius d,ratioOutRadius d,ratioInRadius_pos hd,ratioIn_lt_out hd⟩
lemma ratioBump_one {d:ℕ}(hd:0 < d){x:ℝ}
    (h:ratioInnerLower d ≤ x∧x ≤ ratioInnerUpper d):ratioBump hd x=1:=by
  apply (ratioBump hd).one_of_mem_closedBall
  change |x-ratioCenter d| ≤ ratioInRadius d
  unfold ratioCenter ratioInRadius
  exact abs_le.mpr (by constructor  <;>  linarith [h.1,h.2])
lemma ratioBump_nonzero_window {d:ℕ}(hd:0 < d){x:ℝ}(hx:ratioBump hd x≠0):
    ratioLower d < x ∧ x < ratioUpper d:=by
  have hmem:x∈Function.support (ratioBump hd):=hx
  rw [(ratioBump hd).support_eq] at hmem
  have h:|x-ratioCenter d| < ratioOutRadius d:=by simpa [ratioBump,Metric.mem_ball,Real.dist_eq] using hmem
  have hq:=abs_lt.mp h
  unfold ratioOutRadius at hq
  have hL:ratioLower d < x:=by linarith [hq.1]
  have hU:2*ratioCenter d-ratioLower d ≤ ratioUpper d:=by
    unfold ratioCenter ratioInnerLower ratioInnerUpper ratioLower ratioUpper
    have hdR:1 ≤ (d:ℝ):=by exact_mod_cast hd
    have hd0:0<(d:ℝ):=by exact_mod_cast hd
    have H:1/(2*(d:ℝ)) ≤ 1/2:=by
      rw [div_le_iff₀ (by positivity:0 < 2*(d:ℝ))]
      linarith
    have H':0 ≤ 1/(4*(d:ℝ)):=by positivity
    linarith
  exact ⟨hL,lt_of_lt_of_le (by linarith [hq.2]) hU⟩
lemma ratioBump_zero_zero {d:ℕ}(hd:0 < d):ratioBump hd 0=0:=by
  by_contra h
  exact (not_lt_of_ge (by unfold ratioLower;positivity)) (ratioBump_nonzero_window hd h).1

def ratioFactor {d:ℕ}(hd:0 < d)(s:CoordinatePair d)(l:ℤ)(ξ:EVec d):ℂ:=
  ratioBump hd ((2:ℝ)^(-l)*(-ξ s.val.1/ξ s.val.2))
lemma ratioFactor_bound {d:ℕ}(hd:0 < d)(s:CoordinatePair d)(l:ℤ)(ξ:EVec d):
    ‖ratioFactor hd s l ξ‖ ≤ 1:=by
  unfold ratioFactor
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ratioBump hd).nonneg]
  exact (ratioBump hd).le_one
lemma ratioFactor_measurable {d:ℕ}(hd:0 < d)(s:CoordinatePair d)(l:ℤ):Measurable (ratioFactor hd s l):=by
  unfold ratioFactor
  apply Complex.continuous_ofReal.measurable.comp
  apply (ratioBump hd).continuous.measurable.comp
  have hm (i:Fin d):Measurable (fun ξ:EVec d=> ξ i):=
    (measurable_pi_apply i).comp ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm).measurable
  exact (((hm s.val.1).neg.div (hm s.val.2)).const_mul _)

def ratioProduct {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(l:Γ → ℤ)(ξ:EVec d):ℂ:=
  ∏s:Γ,ratioFactor hd s.val (l s) ξ
lemma ratioProduct_measurable {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(l:Γ → ℤ):Measurable (ratioProduct hd Γ l):=
  Finset.univ.measurable_prod (fun s _=> ratioFactor_measurable hd s.val (l s))
lemma ratioProduct_bound {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(l:Γ → ℤ)(ξ:EVec d):
    ‖ratioProduct hd Γ l ξ‖ ≤ 1:=by
  unfold ratioProduct
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _=> norm_nonneg _) (fun s _=> ratioFactor_bound hd s.val (l s) ξ)).trans_eq (by simp)

def rectCutoff {d:ℕ}(ξ:EVec d):ℂ:=∏i,dyadicCutoff (ξ i)
lemma rectCutoff_support {d:ℕ}{ξ:EVec d}(h:rectCutoff ξ≠0):
    ∀i:Fin d,1/2 < |ξ i| ∧ |ξ i| < 2:=by
  intro i
  have hn:dyadicCutoff (ξ i)≠0:=by
    intro hn
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) hn)
  exact ⟨lt_of_not_ge fun h=> hn (dyadicCutoff_zero_small h),lt_of_not_ge fun h=> hn (dyadicCutoff_zero_large h)⟩

def rectRatioSymbol {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ)(ξ:EVec d):ℂ:=
  rectCutoff ξ*ratioProduct hd Γ (fun s=>  -offset s) ξ

lemma rectRatioSymbol_smooth {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ):
    ContDiff ℝ ∞ (rectRatioSymbol hd Γ offset):=by
  let V:=EVec d
  have hcoord (i:Fin d):ContDiff ℝ ∞ (fun x:V=> x i):=(PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin d=> ℝ) i).contDiff
  have hRect:ContDiff ℝ ∞ (@rectCutoff d):=contDiff_prod (fun i _=> dyadicCutoff_smooth.comp (hcoord i))
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases h:∀i:Fin d,ξ i≠0
  · have hPair:∀s:Γ,ContDiffAt ℝ ∞ (ratioFactor hd s.val (-(offset s))) ξ:=by
      intro s
      unfold ratioFactor
      apply Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      apply (ratioBump hd).contDiffAt.comp ξ
      exact contDiffAt_const.mul ((hcoord s.val.val.1).contDiffAt.neg.div (hcoord s.val.val.2).contDiffAt (h s.val.val.2))
    unfold rectRatioSymbol ratioProduct
    exact hRect.contDiffAt.mul (contDiffAt_prod (fun s _=> hPair s))
  push_neg at h
  obtain ⟨i,hi⟩:=h
  have hEq:rectRatioSymbol hd Γ offset=ᶠ[𝓝 ξ] (fun _=> (0:ℂ)):=by
    have hc:Continuous (fun x:V=> x i):=(hcoord i).continuous
    have hCA:ContinuousAt (fun x:V=> |x i|) ξ:=hc.abs.continuousAt
    have H0:Iio (1/2:ℝ)∈𝓝 (|ξ i|):=Iio_mem_nhds (by rw [hi,abs_zero];norm_num)
    have H:∀ᶠ x in 𝓝 ξ,|x i|<1/2:=hCA.tendsto H0
    filter_upwards [H] with x hx
    unfold rectRatioSymbol rectCutoff
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (dyadicCutoff_zero_small hx.le),zero_mul]
  exact contDiffAt_const.congr_of_eventuallyEq hEq

lemma rectRatioSymbol_compact {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ):
    HasCompactSupport (rectRatioSymbol hd Γ offset):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:EVec d) (2*Real.sqrt d))
  intro ξ hξ
  have hRect:rectCutoff ξ≠0:=by intro h;exact hξ (by simp [rectRatioSymbol,h])
  have hP:∀i:Fin d,|ξ i| ≤ 2:=fun i=> (rectCutoff_support hRect i).2.le
  rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  have hsum:∑i:Fin d,‖ξ i‖^2 ≤ 4*(d:ℝ):=by
    calc
      _ ≤ ∑i:Fin d,(4:ℝ):=Finset.sum_le_sum fun i _=> by
        rw [Real.norm_eq_abs]
        nlinarith [hP i,abs_nonneg (ξ i)]
      _=_:=by simp [mul_comm]
  calc
    _ ≤ √(4*(d:ℝ)):=Real.sqrt_le_sqrt hsum
    _=2*√(d:ℝ):=by rw [Real.sqrt_mul (by norm_num:0 ≤ (4:ℝ))];norm_num

def rectRatioSchwartz {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ):SchwartzMap (EVec d) ℂ:=
  smoothCompactSchwartz (rectRatioSymbol hd Γ offset) (rectRatioSymbol_smooth hd Γ offset) (rectRatioSymbol_compact hd Γ offset)

end
end Directional

end
