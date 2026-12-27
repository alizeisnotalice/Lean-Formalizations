module

public import R407.ActualCornerWitness
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-! ## R407.ActualLocalizedTrace -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

def localizedBasisSet (S:Set (RealMat d)) (t:Γ) : Set ((D×Γ)×Γ) :=
  ((((↑):D→RealMat d)⁻¹' S) ×ˢ {t}) ×ˢ {1}

lemma localizedBasisSet_measurable {S:Set (RealMat d)} (hS:MeasurableSet S) (t:Γ) :
    MeasurableSet (localizedBasisSet D S t) :=
  ((measurable_subtype_coe hS).prod (measurableSet_singleton t)).prod (measurableSet_singleton 1)

include hD in
lemma localizedBasisSet_measure (S:Set (RealMat d)) (t:Γ) :
    orbitProductMeasure (Γ:=Γ) D (localizedBasisSet D S t)=volume (D∩S) := by
  unfold orbitProductMeasure localizedBasisSet
  rw [Measure.prod_prod,Measure.prod_prod,Measure.count_singleton,Measure.count_singleton,mul_one,mul_one]
  unfold orbitDomainMeasure
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy⟩
  · intro hx
    exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩

def orbitLocalBasis (S:Set (RealMat d)) (hS:MeasurableSet S) (hSf:(volume:Measure (RealMat d)) S<∞) (t:Γ) :
    orbitHilbert (Γ:=Γ) D :=
  indicatorConstLp 2 (localizedBasisSet_measurable D hS t).nullMeasurableSet
    (by rw [localizedBasisSet_measure D hD S t];exact (measure_mono inter_subset_right).trans_lt hSf |>.ne) 1

lemma orbitLocalBasis_ae (S:Set (RealMat d)) (hS:MeasurableSet S) (hSf:(volume:Measure (RealMat d)) S<∞) (t:Γ) :
    (orbitLocalBasis D hD S hS hSf t:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      (localizedBasisSet D S t).indicator (fun _=>1) :=
  indicatorConstLp_coeFn

def localizedE (d:ℕ) := {S:Set (RealMat d)//MeasurableSet S ∧ (volume:Measure (RealMat d)) S<∞}

/-- Actual positive localized trace expression on the orbit representation.
This uses genuine Hilbert scalar products of the diagonal local basis
vectors and not a postulated field trace. Full normal/tracial extension is
a separate remaining theorem. -/
def localizedTraceWeight (Y:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D) : ℝ≥0∞ :=
  ⨆ (S:localizedE d) (F:Finset Γ),
    ∑ t∈F, ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
      Y (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ)

lemma corner_localized_inner (E S:Set (RealMat d)) (hE:MeasurableSet E) (hS:MeasurableSet S)
    (hSf:(volume:Measure (RealMat d)) S<∞) (t₀ t:Γ) :
    ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S hS hSf t,
      orbitCornerProj D hD E hE t₀ (orbitLocalBasis D hD S hS hSf t)⟫_ℂ) =
      if t=t₀ then volume (D∩(E∩S)) else 0 := by
  let f:=orbitLocalBasis D hD S hS hSf t
  let Y:=orbitCornerProj D hD E hE t₀
  have h1:=orbitLocalBasis_ae D hD S hS hSf t
  have h2:=orbitCornerProj_ae D hD E hE t₀ f
  rw [L2.inner_def]
  change ENNReal.ofReal (Complex.re (∫p:((D×Γ)×Γ),⟪f p,Y f p⟫_ℂ ∂orbitProductMeasure (Γ:=Γ) D)) = _
  have heq : (∫p:((D×Γ)×Γ),⟪f p,Y f p⟫_ℂ ∂orbitProductMeasure (Γ:=Γ) D) =
      if t=t₀ then ((orbitProductMeasure (Γ:=Γ) D (localizedBasisSet D (E∩S) t)).toReal:ℂ) else 0 := by
    by_cases ht:t=t₀
    · subst t₀
      rw [if_pos rfl]
      have he := integral_congr_ae (μ:=orbitProductMeasure (Γ:=Γ) D) (f:=fun p=>⟪f p,Y f p⟫_ℂ)
        (g:=(localizedBasisSet D (E∩S) t).indicator (fun _=>(1:ℂ))) (by
          filter_upwards [h1,h2] with p hp1 hp2
          change Y f p=if p.1.2=t∧p.1.1.val∈E then f p else 0 at hp2
          change f p=(localizedBasisSet D S t).indicator (fun _=>1) p at hp1
          rw [RCLike.inner_apply,hp2,hp1]
          by_cases hs:p.1.1.val∈S <;> by_cases hE':p.1.1.val∈E <;>
            by_cases ht':p.1.2=t <;> by_cases hr:p.2=1 <;>
            simp [localizedBasisSet,hs,hE',ht',hr])
      rw [he,integral_indicator (localizedBasisSet_measurable D (hE.inter hS) t),
        integral_const,Measure.real,Measure.restrict_apply_univ]
      simp
    · rw [if_neg ht]
      have he := integral_congr_ae (μ:=orbitProductMeasure (Γ:=Γ) D) (f:=fun p=>⟪f p,Y f p⟫_ℂ)
        (g:=fun _=>0) (by
          filter_upwards [h1,h2] with p hp1 hp2
          change Y f p=if p.1.2=t₀∧p.1.1.val∈E then f p else 0 at hp2
          change f p=(localizedBasisSet D S t).indicator (fun _=>1) p at hp1
          rw [RCLike.inner_apply,hp2,hp1]
          by_cases hv:p.1.2=t
          · have hn:p.1.2≠t₀:=fun hh=>ht (hv.symm.trans hh)
            simp [hn]
          · simp [localizedBasisSet,hv])
      simpa using he
  rw [heq]
  by_cases ht:t=t₀
  · rw [if_pos ht,if_pos ht,Complex.ofReal_re,localizedBasisSet_measure D hD]
    exact ENNReal.ofReal_toReal ((measure_mono (show D∩(E∩S)⊆S from fun _ h=>h.2.2)).trans_lt hSf).ne
  · rw [if_neg ht,if_neg ht,Complex.zero_re,ENNReal.ofReal_zero]

theorem localizedTraceWeight_corner (E:Set (RealMat d)) (hE:MeasurableSet E)
    (hED:E⊆D) (hEf:(volume:Measure (RealMat d)) E<∞) (t₀:Γ) :
    localizedTraceWeight D hD (orbitCornerProj D hD E hE t₀)=volume E := by
  apply le_antisymm
  · unfold localizedTraceWeight
    apply iSup_le
    intro S
    apply iSup_le
    intro F
    simp_rw [corner_localized_inner]
    by_cases ht:t₀∈F
    · rw [Finset.sum_eq_single_of_mem t₀ ht]
      · simp only [if_pos rfl]
        exact measure_mono (fun _ h=>h.2.1)
      · intro b hb hne
        simp [hne]
    · rw [Finset.sum_eq_zero]
      · exact zero_le
      · intro b hb
        have hne:b≠t₀:=fun h=>ht (h▸hb)
        simp [hne]
  · unfold localizedTraceWeight
    let S:localizedE d:=⟨E,hE,hEf⟩
    calc
      volume E = ∑t∈({t₀}:Finset Γ), ENNReal.ofReal (Complex.re ⟪
        orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
        orbitCornerProj D hD E hE t₀ (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ) := by
          simp only [Finset.sum_singleton,corner_localized_inner,if_pos rfl,if_true,S,inter_self,inter_eq_right.mpr hED]
      _ ≤ _ := by
        let J:localizedE d→Finset Γ→ℝ≥0∞:=fun S' F=>∑t∈F, ENNReal.ofReal (Complex.re ⟪
          orbitLocalBasis D hD S'.val S'.property.1 S'.property.2 t,
          orbitCornerProj D hD E hE t₀ (orbitLocalBasis D hD S'.val S'.property.1 S'.property.2 t)⟫_ℂ)
        change J S {t₀}≤⨆S',⨆F,J S' F
        exact (le_iSup (J S) {t₀}).trans (le_iSup (fun S'=>⨆F,J S' F) S)

end
end R407

end

/-! ## R407.ActualTraceSquare -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (a:Γ→RealMat d→ℂ) (ha:∀g,Measurable (a g)) (C:Γ→ℝ) (hC:∀g x,‖a g x‖≤C g)

def finiteOrbitOp (F:Finset Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  ∑g∈F,(orbitDiagonal D (a g ∘ orbitBase ρ D)
    ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _)).comp (orbitShiftOp D hD g)

lemma finiteOrbitOp_ae (F:Finset Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (finiteOrbitOp ρ D hD a ha C hC F f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>∑g∈F,a g (realDualAct ρ p.1.2 p.1.1.val)*f (orbitShiftMap D g p) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [finiteOrbitOp,Finset.sum_empty,_root_.zero_apply];exact Lp.coeFn_zero ℂ 2 _
  | @insert g F hg ih =>
    have he:finiteOrbitOp ρ D hD a ha C hC (insert g F)=
      (orbitDiagonal D (a g ∘ orbitBase ρ D) ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _)).comp (orbitShiftOp D hD g)+
      finiteOrbitOp ρ D hD a ha C hC F := by simp only [finiteOrbitOp,Finset.sum_insert hg]
    rw [he,_root_.add_apply]
    have h1:=orbitDiagonal_ae D (a g ∘ orbitBase ρ D) ((ha g).comp (orbitBase_measurable ρ D))
      (fun p=>hC g _) (orbitShiftOp D hD g f)
    have h2:=orbitShiftOp_ae D hD g f
    have h3:=Lp.coeFn_add (((orbitDiagonal D (a g ∘ orbitBase ρ D)
      ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _)).comp (orbitShiftOp D hD g)) f)
      (finiteOrbitOp ρ D hD a ha C hC F f)
    filter_upwards [ih,h1,h2,h3] with p hp0 hp1 hp2 hp3
    rw [hp3,Finset.sum_insert hg]
    change orbitDiagonal D (a g ∘ orbitBase ρ D) ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _) (orbitShiftOp D hD g f) p+
      finiteOrbitOp ρ D hD a ha C hC F f p=_
    rw [hp0,hp1,hp2]
    rfl

lemma finiteOrbitOp_localBasis_ae (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0)
    (S:Set (RealMat d)) (hS:MeasurableSet S) (hSf:(volume:Measure (RealMat d)) S<∞) (s:Γ) :
    (finiteOrbitOp ρ D hD a ha C hC F (orbitLocalBasis D hD S hS hSf s):(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈S∧p.2=1 then actualField ρ a p.1.1.val p.1.2 s else 0 := by
  let f:=orbitLocalBasis D hD S hS hSf s
  have h1:=finiteOrbitOp_ae ρ D hD a ha C hC F f
  have h2:∀ᵐ p ∂orbitProductMeasure (Γ:=Γ) D,∀g:Γ,
      f (orbitShiftMap D g p)=(localizedBasisSet D S s).indicator (fun _=>1) (orbitShiftMap D g p) :=
    ae_all_iff.mpr (fun g=>(orbitShiftMap_preserving D hD g).quasiMeasurePreserving.ae (orbitLocalBasis_ae D hD S hS hSf s))
  filter_upwards [h1,h2] with p hp1 hp2
  rw [hp1]
  simp_rw [hp2]
  by_cases hS':p.1.1.val∈S <;> by_cases hR:p.2=1
  · have hp (g:Γ) : (localizedBasisSet D S s).indicator (fun _=>(1:ℂ)) (orbitShiftMap D g p) =
        if g=p.1.2*s⁻¹ then 1 else 0 := by
      have hiff:g⁻¹*p.1.2=s↔g=p.1.2*s⁻¹ := by
        constructor
        · intro h
          have hh:=congrArg (fun x:Γ=>g*x*s⁻¹) h
          have he : g*s*s⁻¹=g := by group
          simpa [he,←mul_assoc] using hh.symm
        · rintro rfl
          group
      by_cases hg:g=p.1.2*s⁻¹ <;> simp [localizedBasisSet,orbitShiftMap,hS',hR,hiff,hg]
    simp_rw [hp]
    rw [if_pos ⟨hS',hR⟩]
    by_cases ht:p.1.2*s⁻¹∈F
    · rw [Finset.sum_eq_single_of_mem _ ht]
      · simp [actualField]
      · intro g hg hne; simp [hne]
    · rw [actualField,hF _ ht,Finset.sum_eq_zero]
      intro g hg
      have hne:g≠p.1.2*s⁻¹:=fun h=>ht (h▸hg)
      simp [hne]
  all_goals simp [localizedBasisSet,orbitShiftMap,hS',hR]

-- A direct Fubini receiver for such genuine basis-vector output fields.
include hD in
lemma localBasis_field_energy (q:RealMat d→Γ→ℂ) (hq:∀t,Measurable (fun x=>q x t))
    (S:Set (RealMat d)) (hS:MeasurableSet S) :
    ∫⁻p:(D×Γ)×Γ,‖(if p.1.1.val∈S∧p.2=1 then q p.1.1.val p.1.2 else (0:ℂ))‖ₑ^2 ∂orbitProductMeasure (Γ:=Γ) D =
      ∫⁻x in D∩S,∑'t:Γ,‖q x t‖ₑ^2 ∂volume := by
  let k:((D×Γ)×Γ)→ℝ≥0∞:=fun p=>‖(if p.1.1.val∈S∧p.2=1 then q p.1.1.val p.1.2 else (0:ℂ))‖ₑ^2
  have hk:Measurable k := by
    have hq':Measurable (fun p:D×Γ=>q p.1.val p.2):=measurable_from_prod_countable_left (fun t=>(hq t).comp measurable_subtype_coe)
    have hset:MeasurableSet {p:(D×Γ)×Γ|p.1.1.val∈S∧p.2=1}:=
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)) hS).inter
        (measurable_snd (measurableSet_singleton (1:Γ)))
    exact ((hq'.comp measurable_fst).ite hset measurable_const).enorm.pow_const 2
  have h1:=lintegral_prod (μ:=(orbitDomainMeasure D).prod (Measure.count:Measure Γ))
    (ν:=(Measure.count:Measure Γ)) k hk.aemeasurable
  have h2 (p:D×Γ) :
      (∫⁻ r:Γ,k (p,r) ∂Measure.count)=(S.indicator (fun x=>‖q x p.2‖ₑ^2)) p.1.val := by
    rw [lintegral_count]
    rw [tsum_eq_single 1]
    · by_cases hx:p.1.val∈S <;> simp [k,hx]
    · intro r hr; simp [k,hr]
  change (∫⁻p,k p ∂((orbitDomainMeasure D).prod (Measure.count:Measure Γ)).prod Measure.count)=_
  rw [h1]
  simp_rw [h2]
  have hm:Measurable (fun p:D×Γ=>(S.indicator (fun x=>‖q x p.2‖ₑ^2)) p.1.val) :=
    measurable_from_prod_countable_left (fun t=>(((hq t).enorm.pow_const 2).indicator hS).comp measurable_subtype_coe)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_count]
  have hh : ∀x:D,(∑'t:Γ,(S.indicator (fun y=>‖q y t‖ₑ^2)) x.val)=
      S.indicator (fun y=>∑'t:Γ,‖q y t‖ₑ^2) x.val := by
    intro x
    by_cases hx:x.val∈S <;> simp [hx]
  simp_rw [hh]
  change ∫⁻x:D,S.indicator (fun y=>∑'t:Γ,‖q y t‖ₑ^2) x.val ∂Measure.comap ((↑):D→RealMat d) volume=_
  rw [lintegral_subtype_comap hD,lintegral_indicator hS,Measure.restrict_restrict hS,Set.inter_comm]

theorem finiteOrbitLocalBasis_square (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0)
    (S:Set (RealMat d)) (hS:MeasurableSet S) (hSf:(volume:Measure (RealMat d)) S<∞) (s:Γ) :
    ENNReal.ofReal (‖finiteOrbitOp ρ D hD a ha C hC F (orbitLocalBasis D hD S hS hSf s)‖^2)=
      ∫⁻x in D∩S,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume := by
  rw [actualLp2_energy]
  have h:=finiteOrbitOp_localBasis_ae ρ D hD a ha C hC F hF S hS hSf s
  calc
    _ = ∫⁻p:(D×Γ)×Γ,‖(if p.1.1.val∈S∧p.2=1 then actualField ρ a p.1.1.val p.1.2 s else (0:ℂ))‖ₑ^2 ∂orbitProductMeasure (Γ:=Γ) D := by
      apply lintegral_congr_ae
      filter_upwards [h] with p hp
      rw [hp]
    _ = _ := localBasis_field_energy D hD (fun x t=>actualField ρ a x t s)
      (fun t=>(ha (t*s⁻¹)).comp (realDualAct_measurable ρ t)) S hS

lemma localized_integral_sup (f:RealMat d→ℝ≥0∞) (hf:Measurable f) :
    (⨆S:localizedE d,∫⁻x in D∩S.val,f x ∂volume)=∫⁻x in D,f x ∂volume := by
  apply le_antisymm
  · exact iSup_le (fun S=>lintegral_mono_set inter_subset_left)
  · let T:ℕ→Set (RealMat d):=spanningSets volume
    have hTm:∀n,MeasurableSet (T n):=measurableSet_spanningSets volume
    have hF:(fun x=>⨆n,(T n).indicator f x)=f := by
      funext x
      apply le_antisymm
      · apply iSup_le
        intro n
        by_cases hx:x∈T n <;> simp [hx]
      · have hx:x∈⋃n,T n := by rw [show ⋃n,T n=univ from iUnion_spanningSets volume]; simp
        obtain ⟨n,hn⟩:=mem_iUnion.mp hx
        exact le_iSup_of_le n (by rw [indicator_of_mem hn])
    have hmono : Monotone (fun n=> (T n).indicator f) := by
      intro n m hnm x
      exact indicator_le_indicator_of_subset (monotone_spanningSets volume hnm) (fun _=>zero_le) x
    have hI:(∫⁻x in D,f x ∂volume)=⨆n,∫⁻x in D∩T n,f x ∂volume := by
      conv_lhs => rw [←hF]
      rw [lintegral_iSup (fun n=>hf.indicator (hTm n)) hmono]
      congr 1
      funext n
      rw [lintegral_indicator (hTm n),Measure.restrict_restrict (hTm n),inter_comm]
    rw [hI]
    exact iSup_le (fun n=>le_iSup_of_le (⟨T n,hTm n,measure_spanningSets_lt_top volume n⟩:localizedE d) le_rfl)

theorem finiteOrbit_trace_square (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0) :
    let Y:=finiteOrbitOp ρ D hD a ha C hC F
    localizedTraceWeight D hD (star Y * Y)=
      ∫⁻x in D,∑'s:Γ,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume := by
  dsimp only
  let Y:=finiteOrbitOp ρ D hD a ha C hC F
  have hInner (v:orbitHilbert (Γ:=Γ) D) :
      Complex.re ⟪v,(star Y * Y) v⟫_ℂ=‖Y v‖^2 := by
    change Complex.re ⟪v,ContinuousLinearMap.adjoint Y (Y v)⟫_ℂ=_
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    change Complex.re ((↑(‖Y v‖:ℝ):ℂ) ^ (2:ℕ))= _
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  have hrow (s:Γ) : Measurable (fun x:RealMat d=>∑'t:Γ,‖actualField ρ a x t s‖ₑ^2) :=
    Measurable.tsum (fun t=>((ha (t*s⁻¹)).comp (realDualAct_measurable ρ t)).enorm.pow_const 2)
  change localizedTraceWeight D hD (star Y * Y)=_
  unfold localizedTraceWeight
  simp_rw [hInner]
  dsimp only [Y]
  simp_rw [finiteOrbitLocalBasis_square ρ D hD a ha C hC F hF]
  rw [iSup_comm]
  have hi (T:Finset Γ) :
      (⨆S:localizedE d,∑s∈T,∫⁻x in D∩S.val,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume)=
      ∑s∈T,∫⁻x in D,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume := by
    simp_rw [←lintegral_finsetSum T (fun s _=>hrow s)]
    exact localized_integral_sup D (fun x=>∑s∈T,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2)
      (Finset.measurable_sum T (fun s _=>hrow s))
  simp_rw [hi,←ENNReal.tsum_eq_iSup_sum,←lintegral_tsum (fun s=>(hrow s).aemeasurable)]

/-- Exact actual square energy on finite-label group convolution fields
for the explicit localized trace functional. The source operator is the
genuine bounded frequency diagonal times regular shift field. -/
theorem finiteOrbit_trace_Plancherel (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0)
    (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume) :
    let Y:=finiteOrbitOp ρ D hD a ha C hC F
    localizedTraceWeight D hD (star Y * Y)=∑'g:Γ,∫⁻ξ,‖a g ξ‖ₑ^2 ∂volume := by
  dsimp only
  rw [finiteOrbit_trace_square ρ D hD a ha C hC F hF]
  have hswap (x:RealMat d) : (∑'s:Γ,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2)=
      ∑'t:Γ,∑'s:Γ,‖actualField ρ a x t s‖ₑ^2:=ENNReal.tsum_comm
  simp_rw [hswap]
  exact actual_field_energy ρ D hdis a ha

end
end R407

end

/-! ## R407.ActualWeakConvolution -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)

lemma matChar_joint_measurable :
    Measurable (fun p:RealMat d×RealMat d=>matChar p.1 p.2) := by
  have hpair : Measurable (fun p:RealMat d×RealMat d=>matPairing p.1 p.2) := by
    simp_rw [←matEuclidean_inner]
    exact continuous_inner.measurable.comp
      (((matEuclidean d).toContinuousLinearEquiv.continuous.measurable.comp measurable_fst).prodMk
       ((matEuclidean d).toContinuousLinearEquiv.continuous.measurable.comp measurable_snd))
  exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul hpair)).mul measurable_const)

lemma orbitDiagonal_pairing (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (u v:orbitHilbert (Γ:=Γ) D) :
    ⟪u,orbitDiagonal D b hb hC v⟫_ℂ =
      ∫ p:((D×Γ)×Γ),b p.1*(star (u p)*v p) ∂orbitProductMeasure (Γ:=Γ) D := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [orbitDiagonal_ae D b hb hC v] with p hp
  rw [RCLike.inner_apply,starRingEnd_apply,hp]
  ring

/-- Actual weak integral of one group-coordinate physical convolution
fiber. Fourier conjugation and true Fubini show that the genuine spatial
frequency representation is the integral of the conjugated regular
operators, rather than a stipulated matrix multiplier. -/
theorem actual_single_fiber_weak_convolution
    (f:RealMat d→ℂ) (hf:Integrable f) (hfm:Measurable f)
    (a:RealMat d→ℂ) (ha:Measurable a) {C:ℝ} (hC:∀ξ,‖a ξ‖≤C)
    (haF:∀ξ,a ξ=matFourierIntegral f ξ)
    (g:Γ) (u v:orbitHilbert (Γ:=Γ) D) :
    ⟪u,(orbitDiagonal D (a ∘ orbitBase ρ D) (ha.comp (orbitBase_measurable ρ D))
        (fun p=>hC _) (orbitShiftOp D hD g v))⟫_ℂ =
    ∫w:RealMat d,f w*⟪u,orbitDiagonalCharacter ρ D w (orbitShiftOp D hD g v)⟫_ℂ := by
  letI : SigmaFinite (orbitDomainMeasure D) := by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  let Z:=orbitProductMeasure (Γ:=Γ) D
  haveI : SigmaFinite Z := by unfold Z orbitProductMeasure;infer_instance
  let v':=orbitShiftOp D hD g v
  let J:((D×Γ)×Γ)→ℂ:=fun p=>star (u p)*v' p
  have hJ:Integrable J Z := by
    simpa only [J,RCLike.inner_apply,starRingEnd_apply,mul_comm] using L2.integrable_inner (𝕜:=ℂ) u v'
  have hJm:Measurable J:=(continuous_star.measurable.comp (Lp.stronglyMeasurable u).measurable).mul
    (Lp.stronglyMeasurable v').measurable
  let K:RealMat d×((D×Γ)×Γ)→ℂ:=fun p=>f p.1*matChar p.1 (orbitBase ρ D p.2.1)*J p.2
  have hKm:Measurable K := by
    exact ((hfm.comp measurable_fst).mul ((matChar_joint_measurable (d:=d)).comp
      (measurable_fst.prodMk ((orbitBase_measurable ρ D).comp measurable_snd.fst)))).mul (hJm.comp measurable_snd)
  have hK:Integrable K (volume.prod Z) := by
    apply (hf.norm.mul_prod hJ.norm).mono' hKm.aestronglyMeasurable
    filter_upwards with p
    change ‖f p.1*matChar p.1 (orbitBase ρ D p.2.1)*J p.2‖≤‖f p.1‖*‖J p.2‖
    rw [norm_mul,norm_mul,matChar_norm,mul_one]
  have hp:=integral_prod_symm K hK
  have hw:=integral_prod K hK
  have hL:(∫w:RealMat d,f w*⟪u,orbitDiagonalCharacter ρ D w v'⟫_ℂ)=∫ p,K p ∂volume.prod Z := by
    rw [hw]
    apply integral_congr_ae
    filter_upwards with w
    have hDg:=orbitDiagonal_pairing D (matChar w ∘ orbitBase ρ D)
      ((matChar_cont w).measurable.comp (orbitBase_measurable ρ D)) (fun p=>(matChar_norm w _).le) u v'
    change ⟪u,orbitDiagonalCharacter ρ D w v'⟫_ℂ = _ at hDg
    rw [hDg,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    unfold K J
    change f w*(matChar w (orbitBase ρ D p.1)*(star (u p)*v' p))=
      f w*matChar w (orbitBase ρ D p.1)*(star (u p)*v' p)
    ring
  have hR:⟪u,orbitDiagonal D (a ∘ orbitBase ρ D) (ha.comp (orbitBase_measurable ρ D))
        (fun p=>hC _) v'⟫_ℂ=∫ p,K p ∂volume.prod Z := by
    rw [orbitDiagonal_pairing, hp]
    apply integral_congr_ae
    filter_upwards with p
    change a (orbitBase ρ D p.1)*J p =
      ∫ w:RealMat d,f w*matChar w (orbitBase ρ D p.1)*J p
    rw [integral_mul_const,haF]
    unfold matFourierIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    unfold matChar
    exact mul_comm _ _
  exact hR.trans hL.symm

variable (a:Γ→RealMat d→ℂ) (ha:∀g,Measurable (a g)) (C:Γ→ℝ) (hC:∀g x,‖a g x‖≤C g)

/-- Every finite group-frequency field operator really belongs to the
spatial VN algebra already identified by the actual group regular action. -/
theorem finiteOrbitOp_mem_tensor (F:Finset Γ) :
    finiteOrbitOp ρ D hD a ha C hC F ∈ Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  unfold finiteOrbitOp
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g hg
  have hc:0≤C g:=(norm_nonneg (a g 0)).trans (hC g 0)
  have hDg:=tensor_commutes_diagonal D hD T hT (a g ∘ orbitBase ρ D)
      ((ha g).comp (orbitBase_measurable ρ D)) hc (fun p=>hC g _)
  have hS:=tensor_commutes_shift D hD T hT g
  change T.comp ((orbitDiagonal D (a g ∘ orbitBase ρ D)
    ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _)).comp (orbitShiftOp D hD g))=_
  rw [←ContinuousLinearMap.comp_assoc,hDg,ContinuousLinearMap.comp_assoc,hS,←ContinuousLinearMap.comp_assoc]
  rfl

variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩

def finiteHaarConvolution (F:Finset Γ) : HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ) :=
  conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis).symm (finiteOrbitOp ρ D hD a ha C hC F)

theorem finiteHaarConvolution_mem_VN (F:Finset Γ) :
    finiteHaarConvolution ρ D hD a ha C hC hDX hU hdis F ∈ actualAmbientVN ρ := by
  let U:=actualOrbitHilbertEquiv ρ D hD hDX hU hdis
  have h:=finiteOrbitOp_mem_tensor ρ D hD a ha C hC F
  rw [←actual_VN_tensor_bicommutant ρ D hD hDX hU hdis] at h
  obtain ⟨T,hT,he⟩:=h
  have h' := congrArg (conjugateOperator U.symm) he
  have hh:conjugateOperator U.symm (conjugateOperator U T)=T:=conjugate_symm U.symm T
  rw [hh] at h'
  change T=finiteHaarConvolution ρ D hD a ha C hC hDX hU hdis F at h'
  exact h' ▸ hT

/-- Actual weak regular-convolution identity on the physical Haar Hilbert
space for every integrable finite-label family with its true Fourier
coefficients. This ties the exact spatial tensor proof to actual left
convolution, and not a stipulated operator interpretation of the entries. -/
theorem actual_finite_weak_convolution (F:Finset Γ)
    (f:Γ→RealMat d→ℂ) (hf:∀g∈F,Integrable (f g)) (hfm:∀g∈F,Measurable (f g))
    (haF:∀g∈F,∀ξ,a g ξ=matFourierIntegral (f g) ξ)
    (u v:HaarHilbert (actualHaar ρ)) :
    ⟪u,finiteHaarConvolution ρ D hD a ha C hC hDX hU hdis F v⟫_ℂ =
      ∑g∈F,∫w:RealMat d,f g w*⟪u,regularOp (actualHaar ρ) (actualGPair ρ w g) v⟫_ℂ := by
  let U:=actualOrbitHilbertEquiv ρ D hD hDX hU hdis
  change ⟪u,U.symm (finiteOrbitOp ρ D hD a ha C hC F (U v))⟫_ℂ=_
  rw [←U.inner_map_map,LinearIsometryEquiv.apply_symm_apply]
  unfold finiteOrbitOp
  rw [_root_.sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [ContinuousLinearMap.comp_apply]
  rw [actual_single_fiber_weak_convolution ρ D hD (f g) (hf g hg) (hfm g hg)
    (a g) (ha g) (hC g) (haF g hg) g (U u) (U v)]
  apply integral_congr_ae
  filter_upwards with w
  have he:=conjugateRegular_eq ρ D hD hDX hU hdis w g
  have he' := congrArg (fun A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>A (U v)) he
  change U (regularOp (actualHaar ρ) (actualGPair ρ w g) (U.symm (U v))) =
    orbitDiagonalCharacter ρ D w (orbitShiftOp D hD g (U v)) at he'
  rw [LinearIsometryEquiv.symm_apply_apply] at he'
  rw [←he',U.inner_map_map]

end
end R407

end

/-! ## R407.ActualTraceCommutants -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Every bounded measurable multiplier on x and the independent r
multiplicity lies in the commutant of the spatial tensor generators. -/
def orbitFixedMultiplier (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C) :
    orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  boundedMulOp (fun p:(D×Γ)×Γ=>b (p.1.1,p.2))
    (hb.comp (measurable_fst.fst.prodMk measurable_snd)) (fun p=>hC _)

lemma orbitFixedMultiplier_ae (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (f:orbitHilbert (Γ:=Γ) D) :
    (orbitFixedMultiplier D b hb hC f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>b (p.1.1,p.2)*f p := boundedMulOp_ae _ _ _ f

lemma orbitFixedMultiplier_commutes_diag (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (a:D×Γ→ℂ) (ha:Measurable a) {A:ℝ} (hA:∀p,‖a p‖≤A) :
    (orbitFixedMultiplier D b hb hC).comp (orbitDiagonal D a ha hA)=
      (orbitDiagonal D a ha hA).comp (orbitFixedMultiplier D b hb hC) := by
  ext f
  filter_upwards [orbitFixedMultiplier_ae D b hb hC (orbitDiagonal D a ha hA f),
    orbitDiagonal_ae D a ha hA f,
    orbitDiagonal_ae D a ha hA (orbitFixedMultiplier D b hb hC f),orbitFixedMultiplier_ae D b hb hC f] with p h1 h2 h3 h4
  change orbitFixedMultiplier D b hb hC (orbitDiagonal D a ha hA f) p =
    orbitDiagonal D a ha hA (orbitFixedMultiplier D b hb hC f) p
  rw [h1,h2,h3,h4]
  ring

lemma orbitFixedMultiplier_commutes_shift (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (g:Γ) :
    (orbitFixedMultiplier D b hb hC).comp (orbitShiftOp D hD g)=
      (orbitShiftOp D hD g).comp (orbitFixedMultiplier D b hb hC) := by
  ext f
  have h4:=(orbitShiftMap_preserving D hD g).quasiMeasurePreserving.ae (orbitFixedMultiplier_ae D b hb hC f)
  filter_upwards [orbitFixedMultiplier_ae D b hb hC (orbitShiftOp D hD g f),
    orbitShiftOp_ae D hD g f,orbitShiftOp_ae D hD g (orbitFixedMultiplier D b hb hC f),h4] with p h1 h2 h3 h4
  change orbitFixedMultiplier D b hb hC (orbitShiftOp D hD g f) p =
    orbitShiftOp D hD g (orbitFixedMultiplier D b hb hC f) p
  rw [h1,h2,h3,h4]
  rfl

theorem orbitFixedMultiplier_mem_centralizer (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C) :
    orbitFixedMultiplier D b hb hC∈Set.centralizer (tensorUnitSet (Γ:=Γ) D hD) := by
  apply Set.mem_centralizer_iff.mpr
  rintro _ ⟨a,ha,C',hC0,hCa,t,s,rfl⟩
  change (orbitMatrixUnit D hD a ha hC0 hCa t s).comp (orbitFixedMultiplier D b hb hC) =
    (orbitFixedMultiplier D b hb hC).comp (orbitMatrixUnit D hD a ha hC0 hCa t s)
  unfold orbitMatrixUnit
  rw [ContinuousLinearMap.comp_assoc,←orbitFixedMultiplier_commutes_shift D hD b hb hC,
    ←ContinuousLinearMap.comp_assoc,←orbitFixedMultiplier_commutes_diag D b hb hC,
    ContinuousLinearMap.comp_assoc]

def xProjection (S:Set (RealMat d)) (hS:MeasurableSet S) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  orbitFixedMultiplier D (C:=1) (fun p:D×Γ=>S.indicator (fun _=>(1:ℂ)) p.1.val)
    ((measurable_const.indicator hS).comp (measurable_subtype_coe.comp measurable_fst))
    (fun p=>by by_cases hp:p.1.val∈S <;> simp [hp])

def rProjection (r:Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  orbitFixedMultiplier D (C:=1) (fun p:D×Γ=>({r}:Set Γ).indicator (fun _=>(1:ℂ)) p.2)
    ((measurable_const.indicator (measurableSet_singleton r)).comp measurable_snd)
    (fun p=>by by_cases hp:p.2=r <;> simp [hp])

lemma xProjection_ae (S:Set (RealMat d)) (hS:MeasurableSet S) (f:orbitHilbert (Γ:=Γ) D) :
    (xProjection (Γ:=Γ) D S hS f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈S then f p else 0 := by
  have h:=orbitFixedMultiplier_ae D (C:=1) (fun p:D×Γ=>S.indicator (fun _=>(1:ℂ)) p.1.val)
    ((measurable_const.indicator hS).comp (measurable_subtype_coe.comp measurable_fst))
    (fun p=>by by_cases hp:p.1.val∈S <;> simp [hp]) f
  filter_upwards [h] with p hp
  change xProjection D S hS f p=S.indicator (fun _=>1) p.1.1.val*f p at hp
  rw [hp]
  by_cases hx:p.1.1.val∈S <;> simp [hx]

lemma rProjection_ae (r:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (rProjection D r f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.2=r then f p else 0 := by
  have h:=orbitFixedMultiplier_ae D (C:=1) (fun p:D×Γ=>({r}:Set Γ).indicator (fun _=>(1:ℂ)) p.2)
    ((measurable_const.indicator (measurableSet_singleton r)).comp measurable_snd)
    (fun p=>by by_cases hp:p.2=r <;> simp [hp]) f
  filter_upwards [h] with p hp
  change rProjection D r f p=({r}:Set Γ).indicator (fun _=>1) p.2*f p at hp
  rw [hp]
  by_cases hx:p.2=r <;> simp [hx]

lemma xProjection_commutes_VN (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (S:Set (RealMat d)) (hS:MeasurableSet S) :
    (xProjection (Γ:=Γ) D S hS).comp T=T.comp (xProjection (Γ:=Γ) D S hS) :=
  by
    apply (Set.mem_centralizer_iff.mp hT)
    unfold xProjection
    exact orbitFixedMultiplier_mem_centralizer D hD _ _ _

lemma rProjection_commutes_VN (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) (r:Γ) :
    (rProjection D r).comp T=T.comp (rProjection D r) :=
  by
    apply (Set.mem_centralizer_iff.mp hT)
    unfold rProjection
    exact orbitFixedMultiplier_mem_centralizer D hD _ _ _

lemma xProjection_localBasis (S E:Set (RealMat d)) (hS:MeasurableSet S) (hE:MeasurableSet E)
    (hEf:(volume:Measure (RealMat d)) E<∞) (t:Γ) :
    xProjection D S hS (orbitLocalBasis D hD E hE hEf t)=
      orbitLocalBasis D hD (E∩S) (hE.inter hS) ((measure_mono inter_subset_left).trans_lt hEf) t := by
  apply Lp.ext
  filter_upwards [xProjection_ae D S hS (orbitLocalBasis D hD E hE hEf t),
    orbitLocalBasis_ae D hD E hE hEf t,orbitLocalBasis_ae D hD (E∩S) (hE.inter hS)
      ((measure_mono inter_subset_left).trans_lt hEf) t] with p h1 h2 h3
  rw [h1,h2,h3]
  by_cases hS':p.1.1.val∈S <;> by_cases hE':p.1.1.val∈E <;>
    by_cases ht:p.1.2=t <;> by_cases hr:p.2=1 <;> simp [localizedBasisSet,hS',hE',ht,hr]

lemma rProjection_localBasis (E:Set (RealMat d)) (hE:MeasurableSet E)
    (hEf:(volume:Measure (RealMat d)) E<∞) (t:Γ) :
    rProjection D 1 (orbitLocalBasis D hD E hE hEf t)=orbitLocalBasis D hD E hE hEf t := by
  apply Lp.ext
  filter_upwards [rProjection_ae D 1 (orbitLocalBasis D hD E hE hEf t),
    orbitLocalBasis_ae D hD E hE hEf t] with p h1 h2
  rw [h1,h2]
  by_cases h:p.2=1 <;> simp [localizedBasisSet,h]

lemma tensor_localBasis_support (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:(volume:Measure (RealMat d)) E<∞) (t:Γ) :
    ∀ᵐ p ∂orbitProductMeasure (Γ:=Γ) D, (p.1.1.val∉E∨p.2≠1) →
      T (orbitLocalBasis D hD E hE hEf t) p=0 := by
  let v:=orbitLocalBasis D hD E hE hEf t
  have hx := congrArg (fun A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>A v)
      (xProjection_commutes_VN D hD T hT E hE)
  have hr := congrArg (fun A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>A v)
      (rProjection_commutes_VN D hD T hT 1)
  change xProjection D E hE (T v)=T (xProjection D E hE v) at hx
  change rProjection D 1 (T v)=T (rProjection D 1 v) at hr
  have hX:xProjection D E hE v=v:=by dsimp only [v]; rw [xProjection_localBasis D hD E E hE hE hEf t]; simp only [inter_self]
  have hR:rProjection D 1 v=v:=rProjection_localBasis D hD E hE hEf t
  rw [hX] at hx
  rw [hR] at hr
  have hx' := xProjection_ae D E hE (T v)
  have hr' := rProjection_ae D 1 (T v)
  rw [hx] at hx'
  rw [hr] at hr'
  filter_upwards [hx',hr'] with p hxp hrp hp
  rcases hp with h|h
  · simpa [h] using hxp
  · simpa [h] using hrp

end
end R407

end

/-! ## R407.ActualTraceSlices -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

include hD in
lemma orbitDomain_sigmaFinite : SigmaFinite (orbitDomainMeasure D) := by
  unfold orbitDomainMeasure
  refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
  · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
  · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]

lemma xProjection_selfAdjoint (S:Set (RealMat d)) (hS:MeasurableSet S) :
    IsSelfAdjoint (xProjection (Γ:=Γ) D S hS) := by
  let Q:=xProjection (Γ:=Γ) D S hS
  change ContinuousLinearMap.adjoint Q=Q
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [xProjection_ae D S hS g,xProjection_ae D S hS f] with p hg hf
  change ⟪Q g p,f p⟫_ℂ=⟪g p,Q f p⟫_ℂ
  rw [show Q g p=if p.1.1.val∈S then g p else 0 from hg,
    show Q f p=if p.1.1.val∈S then f p else 0 from hf]
  by_cases h:p.1.1.val∈S <;> simp [h]

def orbitSlice (f:orbitHilbert (Γ:=Γ) D) (t r:Γ) (x:D) : ℂ := f ((x,t),r)

include hD in
lemma localBasis_restrict_measure (S:Set (RealMat d)) (t:Γ) :
    (orbitProductMeasure (Γ:=Γ) D).restrict (localizedBasisSet D S t) =
      Measure.map (fun x:D=>((x,t),(1:Γ))) ((orbitDomainMeasure D).restrict (((↑):D→RealMat d)⁻¹' S)) := by
  letI := orbitDomain_sigmaFinite D hD
  unfold orbitProductMeasure localizedBasisSet
  rw [←Measure.prod_restrict,←Measure.prod_restrict,Measure.restrict_singleton,Measure.restrict_singleton,
    Measure.count_singleton,Measure.count_singleton,one_smul,one_smul,Measure.prod_dirac,Measure.prod_dirac,
    Measure.map_map measurable_prodMk_right measurable_prodMk_right]
  rfl

include hD in
lemma orbitLocalBasis_inner (S:Set (RealMat d)) (hS:MeasurableSet S)
    (hSf:(volume:Measure (RealMat d)) S<∞) (t:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    ⟪orbitLocalBasis D hD S hS hSf t,f⟫_ℂ =
      ∫x in (((↑):D→RealMat d)⁻¹' S),orbitSlice D f t 1 x ∂orbitDomainMeasure D := by
  have heq:(fun p:((D×Γ)×Γ)=>⟪orbitLocalBasis D hD S hS hSf t p,f p⟫_ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      (localizedBasisSet D S t).indicator (⇑f) := by
    filter_upwards [orbitLocalBasis_ae D hD S hS hSf t] with p hp
    rw [hp]
    by_cases h:p∈localizedBasisSet D S t <;> simp [h,RCLike.inner_apply]
  rw [L2.inner_def,integral_congr_ae heq,integral_indicator (localizedBasisSet_measurable D hS t),
    localBasis_restrict_measure D hD S t]
  exact ((measurableEmbedding_prod_mk_right (1:Γ)).comp (measurableEmbedding_prod_mk_right t)).integral_map _

include hD in
lemma orbitSlice_integrableOn (S:Set (RealMat d)) (hS:MeasurableSet S)
    (hSf:(volume:Measure (RealMat d)) S<∞) (t:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    IntegrableOn (orbitSlice D f t 1) (((↑):D→RealMat d)⁻¹' S) (orbitDomainMeasure D) := by
  have hi:=L2.integrable_inner (𝕜:=ℂ) (orbitLocalBasis D hD S hS hSf t) f
  have heq:(fun p:((D×Γ)×Γ)=>⟪orbitLocalBasis D hD S hS hSf t p,f p⟫_ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      (localizedBasisSet D S t).indicator (⇑f) := by
    filter_upwards [orbitLocalBasis_ae D hD S hS hSf t] with p hp
    rw [hp]
    by_cases h:p∈localizedBasisSet D S t <;> simp [h,RCLike.inner_apply]
  have hi':Integrable ((localizedBasisSet D S t).indicator (⇑f)) (orbitProductMeasure (Γ:=Γ) D) := hi.congr heq
  have hi'':Integrable (⇑f) ((orbitProductMeasure (Γ:=Γ) D).restrict (localizedBasisSet D S t)) :=
    (integrable_indicator_iff (localizedBasisSet_measurable D hS t)).mp hi'
  rw [localBasis_restrict_measure D hD S t] at hi''
  exact ((measurableEmbedding_prod_mk_right (1:Γ)).comp (measurableEmbedding_prod_mk_right t)).integrable_map_iff.mp hi''

section Conjugation
variable {H K:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (U:H≃ₗᵢ[ℂ]K)
lemma conjugate_star (A:H→L[ℂ]H) : conjugateOperator U (star A)=star (conjugateOperator U A) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change ⟪y,U (ContinuousLinearMap.adjoint A (U.symm x))⟫_ℂ =
    ⟪y,ContinuousLinearMap.adjoint (conjugateOperator U A) x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪y,U (ContinuousLinearMap.adjoint A (U.symm x))⟫_ℂ=⟪U (A (U.symm y)),x⟫_ℂ
  calc
    _=⟪U.symm y,ContinuousLinearMap.adjoint A (U.symm x)⟫_ℂ := by
      rw [←U.inner_map_map (U.symm y) (ContinuousLinearMap.adjoint A (U.symm x)),LinearIsometryEquiv.apply_symm_apply]
    _=⟪A (U.symm y),U.symm x⟫_ℂ:=ContinuousLinearMap.adjoint_inner_right _ _ _
    _=_:=by rw [←U.inner_map_map (A (U.symm y)) (U.symm x),LinearIsometryEquiv.apply_symm_apply]
end Conjugation

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

include ρ hDX hU hdis in
lemma tensorVN_star_mem (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    star T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  rw [←actual_VN_tensor_bicommutant ρ D hD hDX hU hdis] at hT ⊢
  obtain ⟨A,hA,rfl⟩:=hT
  exact ⟨star A,star_mem hA,conjugate_star _ _⟩

end
end R407

end

/-! ## R407.ActualTraceTracial -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma orbitSlice_measurable (f:orbitHilbert (Γ:=Γ) D) (t r:Γ) : Measurable (orbitSlice D f t r) :=
  (Lp.stronglyMeasurable f).measurable.comp (measurable_prodMk_right.comp measurable_prodMk_right)

include ρ hDX hU hdis in
/-- Adjoint entries are complex conjugate transposes on any actual finite
physical localization; derived from projection commutation and testing all
measurable subsets, not assumed as a matrix-field representation theorem. -/
theorem actual_local_adjoint_slice (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:(volume:Measure (RealMat d)) E<∞) (t s:Γ) :
    orbitSlice D (T (orbitLocalBasis D hD E hE hEf s)) t 1
      =ᵐ[(orbitDomainMeasure D).restrict (((↑):D→RealMat d)⁻¹' E)]
      fun x=>star (orbitSlice D (star T (orbitLocalBasis D hD E hE hEf t)) s 1 x) := by
  let μ:=orbitDomainMeasure D
  let E':Set D:=((↑):D→RealMat d)⁻¹' E
  let vs:=orbitLocalBasis D hD E hE hEf s
  let vt:=orbitLocalBasis D hD E hE hEf t
  let u:D→ℂ:=orbitSlice D (T vs) t 1
  let w:D→ℂ:=orbitSlice D (star T vt) s 1
  have hu:Integrable u (μ.restrict E'):=orbitSlice_integrableOn D hD E hE hEf t (T vs)
  have hw:Integrable w (μ.restrict E'):=orbitSlice_integrableOn D hD E hE hEf s (star T vt)
  have hw':Integrable (fun x=>star (w x)) (μ.restrict E') := by
    apply hw.norm.mono' ((continuous_star.measurable.comp (orbitSlice_measurable D (star T vt) s 1)).aestronglyMeasurable)
    filter_upwards with x
    change ‖star (w x)‖≤‖w x‖
    rw [norm_star]
  apply Integrable.ae_eq_of_forall_setIntegral_eq u (fun x=>star (w x)) hu hw'
  intro A hA hAfin
  let S:Set (RealMat d):=((↑):D→RealMat d) '' A
  have hS:MeasurableSet S:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hA
  let W:=E∩S
  let hW:=hE.inter hS
  let hWf:volume W<∞:=(measure_mono inter_subset_left).trans_lt hEf
  let ws:=orbitLocalBasis D hD W hW hWf s
  let wt:=orbitLocalBasis D hD W hW hWf t
  have hpre : ((↑):D→RealMat d)⁻¹' W = A∩E' := by
    rw [show W=E∩S from rfl,preimage_inter,show S=((↑):D→RealMat d) '' A from rfl,
      preimage_image_eq _ Subtype.val_injective]
    exact inter_comm _ _
  have hP:=tensorVN_star_mem D hD ρ hDX hU hdis T hT
  have hcomm:=congrArg (fun B:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>B vt)
    (xProjection_commutes_VN D hD (star T) hP S hS)
  have hpvt : xProjection D S hS vt=wt:=xProjection_localBasis D hD S E hS hE hEf t
  have hpvs : xProjection D S hS vs=ws:=xProjection_localBasis D hD S E hS hE hEf s
  change xProjection D S hS (star T vt)=star T (xProjection D S hS vt) at hcomm
  rw [hpvt] at hcomm
  have hI : ⟪wt,T vs⟫_ℂ=star ⟪ws,star T vt⟫_ℂ := calc
    _=⟪star T wt,vs⟫_ℂ:=(ContinuousLinearMap.adjoint_inner_left T vs wt).symm
    _=⟪xProjection D S hS (star T vt),vs⟫_ℂ:=by rw [hcomm]
    _=⟪star T vt,xProjection D S hS vs⟫_ℂ:=by
      have hself:star (xProjection (Γ:=Γ) D S hS)=xProjection D S hS:=(xProjection_selfAdjoint D S hS).star_eq
      have hh:=ContinuousLinearMap.adjoint_inner_left
        (xProjection (Γ:=Γ) D S hS) vs (star T vt)
      change ⟪star (xProjection D S hS) (star T vt),vs⟫_ℂ=⟪star T vt,xProjection D S hS vs⟫_ℂ at hh
      rwa [hself] at hh
    _=star ⟪ws,star T vt⟫_ℂ:=by rw [hpvs];exact (inner_conj_symm _ _).symm
  have hL:=orbitLocalBasis_inner D hD W hW hWf t (T vs)
  have hR:=orbitLocalBasis_inner D hD W hW hWf s (star T vt)
  change ⟪wt,T vs⟫_ℂ=∫ x in ((↑):D→RealMat d)⁻¹' W,u x ∂μ at hL
  change ⟪ws,star T vt⟫_ℂ=∫ x in ((↑):D→RealMat d)⁻¹' W,w x ∂μ at hR
  rw [hL,hR] at hI
  change (∫ x in ((↑):D→RealMat d)⁻¹' W,u x ∂μ)=
    (starRingEnd ℂ) (∫ x in ((↑):D→RealMat d)⁻¹' W,w x ∂μ) at hI
  rw [←integral_conj,hpre] at hI
  change (∫x in A,u x ∂μ.restrict E')=∫x in A,star (w x) ∂μ.restrict E'
  rw [Measure.restrict_restrict hA]
  exact hI

include hD in
lemma orbitLocal_output_energy (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:(volume:Measure (RealMat d)) E<∞) (s:Γ) :
    ENNReal.ofReal (‖T (orbitLocalBasis D hD E hE hEf s)‖^2)=
      ∫⁻x:D in (((↑):D→RealMat d)⁻¹' E),∑'t:Γ,‖orbitSlice D (T (orbitLocalBasis D hD E hE hEf s)) t 1 x‖ₑ^2 ∂orbitDomainMeasure D := by
  letI := orbitDomain_sigmaFinite D hD
  let f:=T (orbitLocalBasis D hD E hE hEf s)
  let E':Set D:=((↑):D→RealMat d)⁻¹' E
  let S:Set ((D×Γ)×Γ):=(E'×ˢ (Set.univ:Set Γ))×ˢ ({1}:Set Γ)
  have hSm:MeasurableSet S:=((measurable_subtype_coe hE).prod MeasurableSet.univ).prod (measurableSet_singleton 1)
  have hF:(fun p:((D×Γ)×Γ)=>‖f p‖ₑ^2)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      S.indicator (fun p=>‖f p‖ₑ^2) := by
    filter_upwards [tensor_localBasis_support D hD T hT E hE hEf s] with p hp
    by_cases h:p∈S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      have hn:p.1.1.val∉E∨p.2≠1:=by
        by_cases hx:p.1.1.val∈E
        · right
          intro hr
          exact h (by simp [S,E',hx,hr])
        · exact Or.inl hx
      have hfzero:=hp hn
      change f p=0 at hfzero
      simp [hfzero]
  change ENNReal.ofReal (‖f‖^2)=_
  rw [actualLp2_energy f,lintegral_congr_ae hF,lintegral_indicator hSm]
  change (∫⁻p,‖f p‖ₑ^2 ∂(((orbitDomainMeasure D).prod (Measure.count:Measure Γ)).prod Measure.count).restrict S) = _
  rw [show S=(E'×ˢ (Set.univ:Set Γ))×ˢ ({1}:Set Γ) from rfl,←Measure.prod_restrict,
    ←Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_singleton,Measure.count_singleton,one_smul,Measure.prod_dirac]
  rw [(measurableEmbedding_prod_mk_right (1:Γ)).lintegral_map]
  rw [lintegral_prod]
  · simp_rw [lintegral_count]
    rfl
  · exact (((Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_right).enorm.pow_const 2).aemeasurable

include ρ hDX hU hdis in
/-- Tracial square identity for the whole actual spatial VN algebra,
including arbitrary (not merely finite-label or simple) bounded operators. -/
theorem localizedTraceWeight_tracial (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    localizedTraceWeight D hD (star T*T)=localizedTraceWeight D hD (T*star T) := by
  have hP:=tensorVN_star_mem D hD ρ hDX hU hdis T hT
  have hSq (A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D) (f:orbitHilbert (Γ:=Γ) D) :
      Complex.re ⟪f,(star A*A) f⟫_ℂ=‖A f‖^2 := by
    change Complex.re ⟪f,ContinuousLinearMap.adjoint A (A f)⟫_ℂ=_
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    change Complex.re ((↑(‖A f‖:ℝ):ℂ)^(2:ℕ))=_
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  have hstar : T*star T=star (star T)*star T:=by simp only [star_star]
  rw [hstar]
  unfold localizedTraceWeight
  simp_rw [hSq,←ENNReal.tsum_eq_iSup_sum]
  congr 1
  funext E
  simp_rw [orbitLocal_output_energy D hD T hT,orbitLocal_output_energy D hD (star T) hP]
  have h1 (s:Γ) : Measurable (fun x:D=>∑'t:Γ,‖orbitSlice D (T (orbitLocalBasis D hD E.val E.property.1 E.property.2 s)) t 1 x‖ₑ^2) :=
    Measurable.tsum (fun t=>(orbitSlice_measurable D _ t 1).enorm.pow_const 2)
  have h2 (s:Γ) : Measurable (fun x:D=>∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 s)) t 1 x‖ₑ^2) :=
    Measurable.tsum (fun t=>(orbitSlice_measurable D _ t 1).enorm.pow_const 2)
  rw [←lintegral_tsum (fun s=>(h1 s).aemeasurable),←lintegral_tsum (fun s=>(h2 s).aemeasurable)]
  apply lintegral_congr_ae
  have h := ae_all_iff.mpr (fun t:Γ=>ae_all_iff.mpr (fun s:Γ=>actual_local_adjoint_slice ρ D hD hDX hU hdis T hT E.val E.property.1 E.property.2 t s))
  filter_upwards [h] with x hx
  have hSwap : (∑'s:Γ,∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2)
      =∑'t:Γ,∑'s:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2:=ENNReal.tsum_comm
  have hn (z:ℂ):‖star z‖ₑ=‖z‖ₑ:=by simp only [←ofReal_norm,norm_star]
  calc
    _=∑'s:Γ,∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2:=by simp_rw [hx,hn]
    _=_:=hSwap

end
end R407

end

/-! ## R407.ActualTraceNormal -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

abbrev OrbitOp := orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D

def orbitNonnegative (A:OrbitOp (Γ:=Γ) D) : Prop :=
  ∀ f:orbitHilbert (Γ:=Γ) D,0≤Complex.re ⟪f,A f⟫_ℂ

def localTraceSum (Y:OrbitOp (Γ:=Γ) D) (S:localizedE d) (F:Finset Γ) : ℝ≥0∞ :=
  ∑t∈F, ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
      Y (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ)

lemma localizedTraceWeight_eq (Y:OrbitOp (Γ:=Γ) D) :
    localizedTraceWeight D hD Y=⨆S:localizedE d,⨆F:Finset Γ,localTraceSum D hD Y S F := rfl

theorem localizedTraceWeight_mono (A B:OrbitOp (Γ:=Γ) D)
    (h:∀v:orbitHilbert (Γ:=Γ) D, Complex.re ⟪v,A v⟫_ℂ≤Complex.re ⟪v,B v⟫_ℂ) :
    localizedTraceWeight D hD A≤localizedTraceWeight D hD B := by
  rw [localizedTraceWeight_eq,localizedTraceWeight_eq]
  apply iSup_le
  intro S
  apply iSup_le
  intro F
  apply le_trans _ (le_iSup_of_le S (le_iSup (localTraceSum D hD B S) F))
  apply Finset.sum_le_sum
  intro t ht
  exact ENNReal.ofReal_le_ofReal (h _)

/-- Normality under every dominated strongly converging net, a genuine
operator-topological normality statement (in particular increasing
positive bounded nets of VN operators). -/
theorem localizedTraceWeight_normal {ι:Type*} (l:Filter ι) [l.NeBot]
    (Y:ι→OrbitOp (Γ:=Γ) D) (B:OrbitOp (Γ:=Γ) D)
    (hLe:∀i v,Complex.re ⟪v,Y i v⟫_ℂ≤Complex.re ⟪v,B v⟫_ℂ)
    (hStrong:∀v,Tendsto (fun i=>Y i v) l (𝓝 (B v))) :
    localizedTraceWeight D hD B=⨆i,localizedTraceWeight D hD (Y i) := by
  apply le_antisymm
  · rw [localizedTraceWeight_eq]
    apply iSup_le
    intro S
    apply iSup_le
    intro F
    have hlim:Tendsto (fun i=>localTraceSum D hD (Y i) S F) l
        (𝓝 (localTraceSum D hD B S F)) := by
      unfold localTraceSum
      apply tendsto_finsetSum
      intro t ht
      let v:=orbitLocalBasis D hD S.val S.property.1 S.property.2 t
      exact (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp
        (continuous_const.inner continuous_id))).continuousAt.tendsto.comp (hStrong v)
    apply le_of_tendsto' hlim
    intro i
    apply le_trans _ (le_iSup (fun i=>localizedTraceWeight D hD (Y i)) i)
    rw [localizedTraceWeight_eq]
    exact le_iSup_of_le S (le_iSup (localTraceSum D hD (Y i) S) F)
  · exact iSup_le (fun i=>localizedTraceWeight_mono D hD (Y i) B (hLe i))

lemma localTraceSum_add (A B:OrbitOp (Γ:=Γ) D) (hA:orbitNonnegative D A) (hB:orbitNonnegative D B)
    (S:localizedE d) (F:Finset Γ) :
    localTraceSum D hD (A+B) S F=localTraceSum D hD A S F+localTraceSum D hD B S F := by
  unfold localTraceSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [_root_.add_apply,inner_add_right,Complex.add_re,ENNReal.ofReal_add (hA _) (hB _)]

lemma xProjection_idempotent (S:Set (RealMat d)) (hS:MeasurableSet S) :
    (xProjection (Γ:=Γ) D S hS).comp (xProjection D S hS)=xProjection D S hS := by
  ext f
  filter_upwards [xProjection_ae D S hS (xProjection D S hS f),xProjection_ae D S hS f] with p hp1 hp2
  change xProjection D S hS (xProjection D S hS f) p=xProjection D S hS f p
  rw [hp1,hp2]
  by_cases h:p.1.1.val∈S <;> simp [h]

section Compression
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma positive_projection_compression (P A:H→L[ℂ]H) (hPs:IsSelfAdjoint P)
    (hP:P.comp P=P) (hC:P.comp A=A.comp P)
    (hA:∀v:H,0≤Complex.re ⟪v,A v⟫_ℂ) (v:H) :
    Complex.re ⟪P v,A (P v)⟫_ℂ≤Complex.re ⟪v,A v⟫_ℂ := by
  let u:=P v
  let w:=v-u
  have hPu:P u=u:=congrArg (fun T:H→L[ℂ]H=>T v) hP
  have hPw:P w=0:=by
    change P (v-u)=0
    rw [map_sub,hPu,sub_self]
  have hComm (f:H):P (A f)=A (P f):=congrArg (fun T:H→L[ℂ]H=>T f) hC
  have hAdj (f g:H):⟪P f,g⟫_ℂ=⟪f,P g⟫_ℂ:=by
    have h:=ContinuousLinearMap.adjoint_inner_left P g f
    change ⟪star P f,g⟫_ℂ=⟪f,P g⟫_ℂ at h
    simpa only [hPs.star_eq] using h
  have h1:⟪u,A w⟫_ℂ=0 := by
    rw [←hPu,hAdj,hComm,hPw,map_zero,inner_zero_right]
  have h2:⟪w,A u⟫_ℂ=0 := by
    have he:P (A u)=A u:=by rw [hComm,hPu]
    rw [←he,←hAdj,hPw,inner_zero_left]
  have hv:u+w=v:=by dsimp only [w]; abel
  have hI : ⟪v,A v⟫_ℂ=⟪u,A u⟫_ℂ+⟪w,A w⟫_ℂ := by
    rw [←hv,map_add,inner_add_right,inner_add_left,inner_add_left,h1,h2,add_zero,zero_add]
  change Complex.re ⟪u,A u⟫_ℂ≤_
  rw [hI,Complex.add_re]
  exact le_add_of_nonneg_right (hA w)
end Compression

lemma localTraceSum_mono_cells (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) (hYpos:orbitNonnegative D Y)
    (S T:localizedE d) (F G:Finset Γ) (hST:S.val⊆T.val) (hFG:F⊆G) :
    localTraceSum D hD Y S F≤localTraceSum D hD Y T G := by
  unfold localTraceSum
  apply le_trans _ (Finset.sum_le_sum_of_subset hFG)
  apply Finset.sum_le_sum
  intro t ht
  apply ENNReal.ofReal_le_ofReal
  let P:=xProjection (Γ:=Γ) D S.val S.property.1
  let v:=orbitLocalBasis D hD T.val T.property.1 T.property.2 t
  have he:P v=orbitLocalBasis D hD S.val S.property.1 S.property.2 t := by
    change xProjection D S.val S.property.1 (orbitLocalBasis D hD T.val T.property.1 T.property.2 t)=_
    rw [xProjection_localBasis D hD S.val T.val S.property.1 T.property.1 T.property.2 t]
    have hI:T.val∩S.val=S.val:=inter_eq_right.mpr hST
    have hB (E W:Set (RealMat d)) (he:E=W) (hE:MeasurableSet E) (hW:MeasurableSet W)
        (hEf:volume E<∞) (hWf:volume W<∞) :
        orbitLocalBasis D hD E hE hEf t=orbitLocalBasis D hD W hW hWf t := by subst W; rfl
    exact hB _ _ hI _ _ _ _
  rw [←he]
  exact positive_projection_compression P Y (xProjection_selfAdjoint D S.val S.property.1)
    (xProjection_idempotent D S.val S.property.1) (xProjection_commutes_VN D hD Y hY S.val S.property.1) hYpos v

theorem localizedTraceWeight_add (A B:OrbitOp (Γ:=Γ) D)
    (hA:A∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hB:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hApos:orbitNonnegative D A) (hBpos:orbitNonnegative D B) :
    localizedTraceWeight D hD (A+B)=localizedTraceWeight D hD A+localizedTraceWeight D hD B := by
  letI : Nonempty (localizedE d):=⟨⟨∅,MeasurableSet.empty,by simp⟩⟩
  rw [localizedTraceWeight_eq,localizedTraceWeight_eq,localizedTraceWeight_eq]
  apply le_antisymm
  · apply iSup_le
    intro S
    apply iSup_le
    intro F
    rw [localTraceSum_add D hD A B hApos hBpos]
    exact add_le_add (le_iSup_of_le S (le_iSup (localTraceSum D hD A S) F))
      (le_iSup_of_le S (le_iSup (localTraceSum D hD B S) F))
  · simp_rw [ENNReal.iSup_add,ENNReal.add_iSup]
    apply iSup_le
    intro S
    apply iSup_le
    intro F
    apply iSup_le
    intro T
    apply iSup_le
    intro G
    let U:localizedE d:=⟨S.val∪T.val,S.property.1.union T.property.1,
      (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨S.property.2,T.property.2⟩)⟩
    apply le_trans _ (le_iSup_of_le U (le_iSup (localTraceSum D hD (A+B) U) (F∪G)))
    rw [localTraceSum_add D hD A B hApos hBpos]
    exact add_le_add (localTraceSum_mono_cells D hD A hA hApos S U F (F∪G) subset_union_left Finset.subset_union_left)
      (localTraceSum_mono_cells D hD B hB hBpos T U G (F∪G) subset_union_right Finset.subset_union_right)

end
end R407

end

/-! ## R407.ActualTraceExhaustion -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

def finitePsymbol (E:Set (RealMat d)) (F:Finset Γ) (p:D×Γ) : ℂ :=
  if p.1.val∈E ∧ p.2∈F then 1 else 0

lemma finitePsymbol_measurable (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ) :
    Measurable (finitePsymbol D E F) := by
  unfold finitePsymbol
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurable_subtype_coe hE).prod F.finite_toSet.measurableSet

def finiteOrbitProjection (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ) : OrbitOp (Γ:=Γ) D :=
  orbitDiagonal D (finitePsymbol D E F) (finitePsymbol_measurable D E hE F)
    (C:=1) (fun p=>by unfold finitePsymbol; split <;> simp)

lemma finiteOrbitProjection_ae (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ)
    (f:orbitHilbert (Γ:=Γ) D) :
    (finiteOrbitProjection D E hE F f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈E∧p.1.2∈F then f p else 0 := by
  filter_upwards [orbitDiagonal_ae D (finitePsymbol D E F) (finitePsymbol_measurable D E hE F)
    (C:=1) (fun p=>by unfold finitePsymbol;split <;> simp) f] with p hp
  change finiteOrbitProjection D E hE F f p=_
  change finiteOrbitProjection D E hE F f p=finitePsymbol D E F p.1*f p at hp
  rw [hp]
  unfold finitePsymbol
  split <;> simp

lemma finiteOrbitProjection_mem (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ) :
    finiteOrbitProjection D E hE F∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  exact tensor_commutes_diagonal D hD B hB (finitePsymbol D E F)
    (finitePsymbol_measurable D E hE F) (by norm_num:0≤(1:ℝ))
    (fun p=>by unfold finitePsymbol;split <;> simp)

lemma finiteOrbitProjection_proj (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ) :
    (finiteOrbitProjection D E hE F)^2=finiteOrbitProjection D E hE F ∧
      IsSelfAdjoint (finiteOrbitProjection D E hE F) := by
  let P:=finiteOrbitProjection D E hE F
  constructor
  · rw [pow_two]
    ext f
    filter_upwards [finiteOrbitProjection_ae D E hE F (P f),finiteOrbitProjection_ae D E hE F f] with p hp1 hp2
    change P (P f) p=P f p
    rw [hp1,hp2]
    by_cases h:p.1.1.val∈E∧p.1.2∈F <;> simp [h]
  · change ContinuousLinearMap.adjoint P=P
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [finiteOrbitProjection_ae D E hE F g,finiteOrbitProjection_ae D E hE F f] with p hg hf
    change ⟪P g p,f p⟫_ℂ=⟪g p,P f p⟫_ℂ
    rw [show P g p=if p.1.1.val∈E∧p.1.2∈F then g p else 0 from hg,
        show P f p=if p.1.1.val∈E∧p.1.2∈F then f p else 0 from hf]
    by_cases h:p.1.1.val∈E∧p.1.2∈F <;> simp [h]

lemma finiteOrbitProjection_local_inner (E S:Set (RealMat d)) (hE:MeasurableSet E)
    (hS:MeasurableSet S) (hSf:volume S<∞) (F:Finset Γ) (t:Γ) :
    ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S hS hSf t,
      finiteOrbitProjection D E hE F (orbitLocalBasis D hD S hS hSf t)⟫_ℂ) =
      if t∈F then volume (D∩(E∩S)) else 0 := by
  let f:=orbitLocalBasis D hD S hS hSf t
  by_cases ht:t∈F
  · rw [if_pos ht]
    have he:finiteOrbitProjection D E hE F f=orbitCornerProj D hD E hE t f := by
      apply Lp.ext
      filter_upwards [finiteOrbitProjection_ae D E hE F f,orbitCornerProj_ae D hD E hE t f,
        orbitLocalBasis_ae D hD S hS hSf t] with p hP hQ hf
      change finiteOrbitProjection D E hE F f p=orbitCornerProj D hD E hE t f p
      rw [hP,hQ]
      by_cases hpt:p.1.2=t
      · simp [hpt,ht]
      · have hf0:f p=0:=by rw [hf];simp [localizedBasisSet,hpt]
        simp [hf0]
    change ENNReal.ofReal (Complex.re ⟪f,finiteOrbitProjection D E hE F f⟫_ℂ)=_
    rw [he]
    simpa [f] using! corner_localized_inner D hD E S hE hS hSf t t
  · rw [if_neg ht]
    have he:finiteOrbitProjection D E hE F f=0 := by
      apply Lp.ext
      filter_upwards [finiteOrbitProjection_ae D E hE F f,orbitLocalBasis_ae D hD S hS hSf t,
        Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p hP hf hz
      change finiteOrbitProjection D E hE F f p=(0:orbitHilbert (Γ:=Γ) D) p
      rw [hP,hz]
      by_cases hpt:p.1.2=t
      · simp [hpt,ht]
      · have hf0:f p=0:=by rw [hf];simp [localizedBasisSet,hpt]
        simp [hf0]
    change ENNReal.ofReal (Complex.re ⟪f,finiteOrbitProjection D E hE F f⟫_ℂ)=_
    simp [he]

theorem finiteOrbitProjection_trace (E:Set (RealMat d)) (hE:MeasurableSet E)
    (hED:E⊆D) (hEf:volume E<∞) (F:Finset Γ) :
    localizedTraceWeight D hD (finiteOrbitProjection D E hE F)=(F.card:ℝ≥0∞)*volume E := by
  rw [localizedTraceWeight_eq]
  apply le_antisymm
  · apply iSup_le
    intro S
    apply iSup_le
    intro G
    unfold localTraceSum
    simp_rw [finiteOrbitProjection_local_inner D hD E S.val hE S.property.1 S.property.2 F]
    rw [←Finset.sum_filter]
    apply le_trans (Finset.sum_le_sum_of_subset (show G.filter (·∈F)⊆F from fun t ht=>(Finset.mem_filter.mp ht).2))
    rw [Finset.sum_const,nsmul_eq_mul]
    gcongr
    exact fun _ h=>h.2.1
  · let S:localizedE d:=⟨E,hE,hEf⟩
    apply le_trans _ (le_iSup_of_le S (le_iSup (localTraceSum D hD (finiteOrbitProjection D E hE F) S) F))
    unfold localTraceSum
    dsimp only [S]
    simp_rw [finiteOrbitProjection_local_inner D hD E E hE hE hEf F]
    rw [show D∩(E∩E)=E by rw [inter_self,inter_eq_right.mpr hED]]
    rw [Finset.sum_ite_of_true (fun i hi=>hi),Finset.sum_const,nsmul_eq_mul]

local instance : Encodable Γ := Encodable.ofCountable Γ

def orbitExhaustionLabels (n:ℕ) : Finset Γ :=
  (Finset.range n).filterMap (Encodable.decode₂ Γ) (by intro a b x ha hb; exact (Encodable.mem_decode₂.mp ha).symm.trans (Encodable.mem_decode₂.mp hb))

lemma eventually_mem_orbitExhaustionLabels (t:Γ) : ∀ᶠ n in atTop,t∈orbitExhaustionLabels n := by
  filter_upwards [eventually_gt_atTop (Encodable.encode t)] with n hn
  exact (Finset.mem_filterMap (Encodable.decode₂ Γ)).mpr ⟨Encodable.encode t,Finset.mem_range.mpr hn,Encodable.encodek₂ t⟩

def orbitExhaustionSet (n:ℕ) : Set (RealMat d) := D ∩ spanningSets volume n
include hD in
lemma orbitExhaustionSet_measurable (n:ℕ) : MeasurableSet (orbitExhaustionSet D n) :=
  hD.inter (measurableSet_spanningSets volume n)
lemma orbitExhaustionSet_finite (n:ℕ) : volume (orbitExhaustionSet D n)<∞ :=
  (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top volume n)
def orbitFiniteP (n:ℕ) : OrbitOp (Γ:=Γ) D :=
  finiteOrbitProjection D (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionLabels n)

lemma orbitFiniteP_mem (n:ℕ) :
    orbitFiniteP (Γ:=Γ) D hD n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) :=
  finiteOrbitProjection_mem D hD _ _ _
lemma orbitFiniteP_proj (n:ℕ) : (orbitFiniteP (Γ:=Γ) D hD n)^2=orbitFiniteP (Γ:=Γ) D hD n ∧ IsSelfAdjoint (orbitFiniteP (Γ:=Γ) D hD n) :=
  finiteOrbitProjection_proj D _ _ _
lemma orbitFiniteP_trace_finite (n:ℕ) : localizedTraceWeight D hD (orbitFiniteP (Γ:=Γ) D hD n)<∞ := by
  unfold orbitFiniteP
  rw [finiteOrbitProjection_trace D hD (orbitExhaustionSet D n) _ (show orbitExhaustionSet D n⊆D from inter_subset_left) (orbitExhaustionSet_finite D n)]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (orbitExhaustionSet_finite D n)

lemma orbitFiniteP_strong (f:orbitHilbert (Γ:=Γ) D) :
    Tendsto (fun n:ℕ=>orbitFiniteP (Γ:=Γ) D hD n f) atTop (𝓝 f) := by
  let μ:=orbitProductMeasure (Γ:=Γ) D
  let e:ℕ→((D×Γ)×Γ)→ℝ≥0∞:=fun n p=>‖(orbitFiniteP (Γ:=Γ) D hD n f-f) p‖ₑ^2
  let b:((D×Γ)×Γ)→ℝ≥0∞:=fun p=>‖f p‖ₑ^2
  have hpoint (n:ℕ) : e n=ᵐ[μ] fun p=>if p.1.1.val∈orbitExhaustionSet D n∧p.1.2∈orbitExhaustionLabels n then 0 else b p := by
    filter_upwards [finiteOrbitProjection_ae D _ (orbitExhaustionSet_measurable D hD n) (orbitExhaustionLabels n) f,
      Lp.coeFn_sub (orbitFiniteP (Γ:=Γ) D hD n f) f] with p hP hsub
    unfold e
    rw [hsub]
    change ‖orbitFiniteP (Γ:=Γ) D hD n f p-f p‖ₑ^2=_
    change orbitFiniteP (Γ:=Γ) D hD n f p=(if p.1.1.val∈orbitExhaustionSet D n∧p.1.2∈orbitExhaustionLabels n then f p else 0) at hP
    rw [hP]
    by_cases h:p.1.1.val∈orbitExhaustionSet D n∧p.1.2∈orbitExhaustionLabels n <;> simp [h,b]
  have hBound (n:ℕ) : ∀ᵐ p ∂μ,e n p≤b p := by
    filter_upwards [hpoint n] with p hp
    rw [hp]
    split <;> simp
  have hLim : ∀ᵐ p ∂μ,Tendsto (fun n=>e n p) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hpoint] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_spanningSets volume p.1.1.val,eventually_mem_orbitExhaustionLabels p.1.2] with n hn hm
    rw [hp]
    exact (if_pos ⟨⟨p.1.1.property,hn⟩,hm⟩).symm
  have hFin:∫⁻p,b p ∂μ≠∞:=by
    rw [←actualLp2_energy f]
    exact ENNReal.ofReal_ne_top
  have hDCT:=tendsto_lintegral_of_dominated_convergence' b
    (fun n=>((Lp.stronglyMeasurable (orbitFiniteP (Γ:=Γ) D hD n f-f)).measurable.enorm.pow_const 2).aemeasurable)
    hBound hFin hLim
  have he : Tendsto (fun n:ℕ=>ENNReal.ofReal (‖orbitFiniteP (Γ:=Γ) D hD n f-f‖^2)) atTop (𝓝 0) := by
    simp only [lintegral_zero] at hDCT
    exact hDCT.congr (fun n=>(actualLp2_energy (orbitFiniteP (Γ:=Γ) D hD n f-f)).symm)
  have h2:=ENNReal.continuousAt_toReal (x:=0) (by simp) |>.tendsto.comp he
  simp only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  have hnorm:=Real.continuous_sqrt.continuousAt.tendsto.comp h2
  simp only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] at hnorm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
end
end R407

end

/-! ## R407.ActualTraceFaithful -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩

def orbitRMap (r:Γ) (p:(D×Γ)×Γ) : (D×Γ)×Γ := (p.1,r⁻¹*p.2)
include hD in
lemma orbitRMap_preserving (r:Γ) :
    MeasurePreserving (orbitRMap D r) (orbitProductMeasure (Γ:=Γ) D) (orbitProductMeasure (Γ:=Γ) D) :=
  by
    letI:=orbitDomain_sigmaFinite D hD
    exact (MeasurePreserving.id ((orbitDomainMeasure D).prod (Measure.count:Measure Γ))).prod
      (measurePreserving_mul_left Measure.count r⁻¹)

def orbitRShift (r:Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  (Lp.compMeasurePreservingₗᵢ ℂ (orbitRMap D r) (orbitRMap_preserving D hD r) (p:=2) (E:=ℂ)).toContinuousLinearMap

lemma orbitRShift_ae (r:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitRShift D hD r f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>f (orbitRMap D r p) :=
  Lp.coeFn_compMeasurePreserving _ (orbitRMap_preserving D hD r)

lemma orbitRShift_one : orbitRShift D hD (1:Γ)=1 := by
  ext f
  filter_upwards [orbitRShift_ae D hD (1:Γ) f] with p hp
  change orbitRShift D hD (1:Γ) f p=f p
  rw [hp]
  simp [orbitRMap]

lemma orbitRShift_mul (r s:Γ) : orbitRShift D hD (r*s)=orbitRShift D hD r*orbitRShift D hD s := by
  ext f
  have h3:=(orbitRMap_preserving D hD r).quasiMeasurePreserving.ae (orbitRShift_ae D hD s f)
  filter_upwards [orbitRShift_ae D hD (r*s) f,orbitRShift_ae D hD r (orbitRShift D hD s f),h3] with p h1 h2 h3
  change orbitRShift D hD (r*s) f p=orbitRShift D hD r (orbitRShift D hD s f) p
  rw [h1,h2,h3]
  simp [orbitRMap,mul_assoc]

lemma orbitRShift_star (r:Γ) : star (orbitRShift D hD r)=orbitRShift D hD r⁻¹ := by
  have hnorm : ∀ f:orbitHilbert (Γ:=Γ) D,‖orbitRShift D hD r f‖=‖f‖ :=
    fun f=>(Lp.compMeasurePreservingₗᵢ ℂ (orbitRMap D r) (orbitRMap_preserving D hD r) (p:=2) (E:=ℂ)).norm_map f
  have hA:star (orbitRShift D hD r)*orbitRShift D hD r=1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (orbitRShift D hD r)).mp hnorm
  have hB:orbitRShift D hD r*orbitRShift D hD r⁻¹=1 := by rw [←orbitRShift_mul,mul_inv_cancel,orbitRShift_one]
  calc star (orbitRShift D hD r)=star (orbitRShift D hD r)*1:=by rw [mul_one]
    _=star (orbitRShift D hD r)*(orbitRShift D hD r*orbitRShift D hD r⁻¹):=by rw [hB]
    _=(star (orbitRShift D hD r)*orbitRShift D hD r)*orbitRShift D hD r⁻¹:=by rw [mul_assoc]
    _=orbitRShift D hD r⁻¹:=by rw [hA,one_mul]

lemma orbitRShift_commutes_diag (r:Γ) (a:D×Γ→ℂ) (ha:Measurable a) {C:ℝ} (hC:∀p,‖a p‖≤C) :
    (orbitRShift D hD r).comp (orbitDiagonal D a ha hC)=(orbitDiagonal D a ha hC).comp (orbitRShift D hD r) := by
  ext f
  have h1:=(orbitRMap_preserving D hD r).quasiMeasurePreserving.ae (orbitDiagonal_ae D a ha hC f)
  filter_upwards [h1,orbitRShift_ae D hD r (orbitDiagonal D a ha hC f),
    orbitDiagonal_ae D a ha hC (orbitRShift D hD r f),orbitRShift_ae D hD r f] with p hp1 hp2 hp3 hp4
  change orbitRShift D hD r (orbitDiagonal D a ha hC f) p=orbitDiagonal D a ha hC (orbitRShift D hD r f) p
  rw [hp2,hp1,hp3,hp4]
  rfl

lemma orbitRShift_commutes_shift (r g:Γ) :
    (orbitRShift D hD r).comp (orbitShiftOp D hD g)=(orbitShiftOp D hD g).comp (orbitRShift D hD r) := by
  ext f
  have h1:=(orbitRMap_preserving D hD r).quasiMeasurePreserving.ae (orbitShiftOp_ae D hD g f)
  have h2:=(orbitShiftMap_preserving D hD g).quasiMeasurePreserving.ae (orbitRShift_ae D hD r f)
  filter_upwards [h1,h2,orbitRShift_ae D hD r (orbitShiftOp D hD g f),orbitShiftOp_ae D hD g (orbitRShift D hD r f)] with p hp1 hp2 hp3 hp4
  change orbitRShift D hD r (orbitShiftOp D hD g f) p=orbitShiftOp D hD g (orbitRShift D hD r f) p
  rw [hp3,hp1,hp4,hp2]
  rfl

theorem orbitRShift_mem_center (r:Γ) :
    orbitRShift D hD r∈Set.centralizer (tensorUnitSet (Γ:=Γ) D hD) := by
  apply Set.mem_centralizer_iff.mpr
  rintro _ ⟨a,ha,C,hC0,hCa,t,s,rfl⟩
  change (orbitMatrixUnit D hD a ha hC0 hCa t s).comp (orbitRShift D hD r)=
    (orbitRShift D hD r).comp (orbitMatrixUnit D hD a ha hC0 hCa t s)
  unfold orbitMatrixUnit
  rw [ContinuousLinearMap.comp_assoc,←orbitRShift_commutes_shift D hD,
    ←ContinuousLinearMap.comp_assoc,←orbitRShift_commutes_diag D hD,
    ContinuousLinearMap.comp_assoc]

include hD in
lemma orbitRShift_slice_ae (r t q:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    orbitSlice D (orbitRShift D hD r f) t q=ᵐ[orbitDomainMeasure D] orbitSlice D f t (r⁻¹*q) := by
  letI := orbitDomain_sigmaFinite D hD
  have h := (counted_ae_eq ((orbitDomainMeasure D).prod (Measure.count:Measure Γ))
    (Lp.stronglyMeasurable (orbitRShift D hD r f)).measurable
    ((Lp.stronglyMeasurable f).measurable.comp (orbitRMap_preserving D hD r).measurable)).mp
    (orbitRShift_ae D hD r f) q
  have hm1:Measurable (fun p:D×Γ=>orbitRShift D hD r f (p,q)):=
    (Lp.stronglyMeasurable (orbitRShift D hD r f)).measurable.comp measurable_prodMk_right
  have hm2:Measurable (fun p:D×Γ=>f (p,r⁻¹*q)):=(Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_right
  exact (counted_ae_eq (orbitDomainMeasure D) hm1 hm2).mp h t

lemma localizedTrace_square_zero_local (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hZero:localizedTraceWeight D hD (star T*T)=0)
    (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:(volume:Measure (RealMat d)) E<∞) (s:Γ) :
    T (orbitLocalBasis D hD E hE hEf s)=0 := by
  let v:=orbitLocalBasis D hD E hE hEf s
  let J:localizedE d→Finset Γ→ℝ≥0∞:=fun S F=>∑t∈F, ENNReal.ofReal (Complex.re ⟪
    orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
      (star T*T) (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ)
  let S:localizedE d:=⟨E,hE,hEf⟩
  have hle:J S {s}≤⨆W,⨆G,J W G:=(le_iSup (J S) {s}).trans (le_iSup (fun W=>⨆G,J W G) S)
  change J S {s}≤localizedTraceWeight D hD (star T*T) at hle
  rw [hZero] at hle
  have hnorm:Complex.re ⟪v,(star T*T) v⟫_ℂ=‖T v‖^2 := by
    change Complex.re ⟪v,ContinuousLinearMap.adjoint T (T v)⟫_ℂ=_
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    change Complex.re ((↑(‖T v‖:ℝ):ℂ)^(2:ℕ))=_
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  simp only [J,S,Finset.sum_singleton] at hle
  change ENNReal.ofReal (Complex.re ⟪v,(star T*T) v⟫_ℂ)≤0 at hle
  rw [hnorm] at hle
  have hz:ENNReal.ofReal (‖T v‖^2)=0:=le_antisymm hle (zero_le)
  exact norm_eq_zero.mp (by nlinarith [ENNReal.ofReal_eq_zero.mp hz])

/-- Faithfulness of the concrete localized trace on squares of all actual
spatial VN operators, using all measurable finite localization sets and
the independent multiplicity shifts. This does not assume a pointwise
measurable operator decomposition. -/
theorem localizedTraceWeight_faithful (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hZero:localizedTraceWeight D hD (star T*T)=0) : T=0 := by
  letI := orbitDomain_sigmaFinite D hD
  have hB:star T=0 := by
    apply ContinuousLinearMap.ext
    intro g
    let f:=star T g
    have hSlice (t r:Γ):orbitSlice D f t r=ᵐ[orbitDomainMeasure D] 0 := by
      apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      · intro A hA hAf
        let S:Set (RealMat d):=((↑):D→RealMat d) '' A
        have hS:MeasurableSet S:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hA
        have hSf:volume S<∞:=by rw [←(MeasurableEmbedding.subtype_coe hD).comap_apply];exact hAf
        have hpre:((↑):D→RealMat d)⁻¹' S=A:=preimage_image_eq _ Subtype.val_injective
        have hInt:=orbitSlice_integrableOn D hD S hS hSf t (orbitRShift D hD r⁻¹ f)
        rw [hpre] at hInt
        have heq:=orbitRShift_slice_ae D hD r⁻¹ t 1 f
        simp only [inv_inv,mul_one] at heq
        exact hInt.congr (ae_restrict_of_ae heq)
      · intro A hA hAf
        let S:Set (RealMat d):=((↑):D→RealMat d) '' A
        have hS:MeasurableSet S:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hA
        have hSf:volume S<∞:=by rw [←(MeasurableEmbedding.subtype_coe hD).comap_apply];exact hAf
        have hpre:((↑):D→RealMat d)⁻¹' S=A:=preimage_image_eq _ Subtype.val_injective
        let v:=orbitLocalBasis D hD S hS hSf t
        have hTv:T v=0:=localizedTrace_square_zero_local D hD T hZero S hS hSf t
        have hComm:orbitRShift D hD r*T=T*orbitRShift D hD r:=(Set.mem_centralizer_iff.mp hT) _
          (orbitRShift_mem_center D hD r)
        have hcv:=congrArg (fun A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>A v) hComm
        change orbitRShift D hD r (T v)=T (orbitRShift D hD r v) at hcv
        rw [hTv,map_zero] at hcv
        have hInner:⟪orbitRShift D hD r v,f⟫_ℂ=0 := by
          change ⟪orbitRShift D hD r v,ContinuousLinearMap.adjoint T g⟫_ℂ=0
          rw [ContinuousLinearMap.adjoint_inner_right,←hcv,inner_zero_left]
        have hrAdj:=orbitRShift_star D hD r⁻¹
        rw [inv_inv] at hrAdj
        have hInner':⟪v,orbitRShift D hD r⁻¹ f⟫_ℂ=0 := by
          rw [←ContinuousLinearMap.adjoint_inner_left,show ContinuousLinearMap.adjoint (orbitRShift D hD r⁻¹)=orbitRShift D hD r from hrAdj]
          exact hInner
        have hI:=orbitLocalBasis_inner D hD S hS hSf t (orbitRShift D hD r⁻¹ f)
        change ⟪v,orbitRShift D hD r⁻¹ f⟫_ℂ=∫x in ((↑):D→RealMat d)⁻¹' S,orbitSlice D (orbitRShift D hD r⁻¹ f) t 1 x ∂orbitDomainMeasure D at hI
        rw [hInner',hpre] at hI
        have heq:=orbitRShift_slice_ae D hD r⁻¹ t 1 f
        simp only [inv_inv,mul_one] at heq
        exact (integral_congr_ae (ae_restrict_of_ae heq)).symm.trans hI.symm
    apply Lp.ext
    have hAll:(f:((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] 0 := by
      apply (counted_ae_eq ((orbitDomainMeasure D).prod (Measure.count:Measure Γ))
        (Lp.stronglyMeasurable f).measurable measurable_const).mpr
      intro r
      apply (counted_ae_eq (orbitDomainMeasure D)
        ((Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_right) measurable_const).mpr
      exact fun t=>hSlice t r
    exact hAll.trans (Lp.coeFn_zero ℂ 2 _).symm
  have he:=congrArg star hB
  have hz : star (0 : OrbitOp (Γ:=Γ) D) = 0 := star_zero (OrbitOp (Γ:=Γ) D)
  rw [star_star] at he
  exact he.trans hz

end
end R407

end

/-! ## R407.ActualTraceCFC -/

@[expose] public section
namespace R407
open scoped ContinuousFunctionalCalculus
open Filter Set
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

section Generic
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev HOp (H:Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H→L[ℂ]H

/-- Every actual bounded operator commuting with self-adjoint A commutes with
its genuine real continuous functional calculus. Explicit proof through
Stone–Weierstrass dense polynomial functions and the closed commutator
equation, not a hypothesized VN spectral closure. -/
theorem commute_real_cfc (A B:HOp H) (hA:IsSelfAdjoint A) (hBA:Commute B A)
    (f:ℝ→ℝ) (hf:Continuous f) :
    Commute B (cfc f A) := by
  let φ:=cfcHom (R:=ℝ) hA
  let p : C(spectrum ℝ A,ℝ)→Prop:=fun g=>Commute B (φ g)
  have hpClosed:IsClosed {g:C(spectrum ℝ A,ℝ)|p g} := by
    change IsClosed {g:C(spectrum ℝ A,ℝ)|B*φ g=φ g*B}
    exact isClosed_eq (continuous_const.mul (cfcHom_continuous hA)) ((cfcHom_continuous hA).mul continuous_const)
  have hp:∀g:C(spectrum ℝ A,ℝ),p g := by
    intro g
    refine ContinuousMap.induction_on_of_compact (p:=p) ?_ ?_ ?_ ?_ ?_ ?_ g
    · intro r
      change Commute B (φ (ContinuousMap.const (spectrum ℝ A) r))
      have hc:ContinuousMap.const (spectrum ℝ A) r=algebraMap ℝ C(spectrum ℝ A,ℝ) r:=rfl
      rw [hc,AlgHomClass.commutes]
      exact (Algebra.commutes r B).symm
    · change Commute B (φ ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)))
      rw [show φ ((ContinuousMap.id ℝ).restrict (spectrum ℝ A))=A from cfcHom_id hA]
      exact hBA
    · change Commute B (φ (star ((ContinuousMap.id ℝ).restrict (spectrum ℝ A))))
      rw [map_star,show φ ((ContinuousMap.id ℝ).restrict (spectrum ℝ A))=A from cfcHom_id hA,hA.star_eq]
      exact hBA
    · intro g h hg hh
      change Commute B (φ (g+h))
      rw [map_add]
      exact hg.add_right hh
    · intro g h hg hh
      change Commute B (φ (g*h))
      rw [map_mul]
      exact hg.mul_right hh
    · intro g hg
      exact hpClosed.mem_of_frequently_of_tendsto hg tendsto_id
  rw [cfc_apply f A hA hf.continuousOn]
  exact hp _

theorem tensor_cfc_mem_of_bicommutant (S:Set (HOp H)) (A:HOp H)
    (hA:A∈Set.centralizer (Set.centralizer S)) (hself:IsSelfAdjoint A)
    (f:ℝ→ℝ) (hf:Continuous f) :
    cfc f A ∈ Set.centralizer (Set.centralizer S) := by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  exact commute_real_cfc A B hself ((Set.mem_centralizer_iff.mp hA) B hB) f hf

/-- Actual positive operators in the genuine double commutant have a
self-adjoint operator square root inside that same algebra. -/
theorem tensor_positive_sqrt (S:Set (HOp H)) (A:HOp H)
    (hA:A∈Set.centralizer (Set.centralizer S)) (hpos:0≤A) :
    ∃B:HOp H,B∈Set.centralizer (Set.centralizer S)∧IsSelfAdjoint B∧star B*B=A := by
  let B:=cfc Real.sqrt A
  have hself:IsSelfAdjoint A:=IsSelfAdjoint.of_nonneg hpos
  have hBself:IsSelfAdjoint B:=cfc_predicate _ _
  refine ⟨B,tensor_cfc_mem_of_bicommutant S A hA hself Real.sqrt Real.continuous_sqrt,hBself,?_⟩
  rw [hBself.star_eq]
  change cfc Real.sqrt A*cfc Real.sqrt A=A
  rw [←cfc_mul ..]
  have he : cfc (fun x:ℝ=>Real.sqrt x*Real.sqrt x) A=cfc (fun x:ℝ=>x) A :=
    cfc_congr (fun x hx=>Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hpos hx))
  rw [he,cfc_id' ℝ A hself]

end Generic
end
end R407

end

/-! ## R407.ActualTraceSemifinite -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma actual_bicomm_mul {R:Type*} [Monoid R] (S:Set R) {A B:R}
    (hA:A∈Set.centralizer (Set.centralizer S)) (hB:B∈Set.centralizer (Set.centralizer S)) :
    A*B∈Set.centralizer (Set.centralizer S) := by
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  have h1:Commute T A:=Set.mem_centralizer_iff.mp hA T hT
  have h2:Commute T B:=Set.mem_centralizer_iff.mp hB T hT
  exact h1.mul_right h2

lemma actual_real_smul_trace (c:ℝ) (hc:0≤c) (A:OrbitOp (Γ:=Γ) D) :
    localizedTraceWeight D hD ((c:ℂ) • A)=ENNReal.ofReal c*localizedTraceWeight D hD A := by
  rw [localizedTraceWeight_eq,localizedTraceWeight_eq,ENNReal.mul_iSup]
  congr 1
  funext S
  rw [ENNReal.mul_iSup]
  congr 1
  funext F
  unfold localTraceSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [_root_.smul_apply,inner_smul_right,Complex.re_ofReal_mul,ENNReal.ofReal_mul hc]

section Generic
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma actual_square_inner (T:HOp H) (v:H) :
    Complex.re ⟪v,(star T*T) v⟫_ℂ=‖T v‖^2 := by
  change Complex.re ⟪v,ContinuousLinearMap.adjoint T (T v)⟫_ℂ=_
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change Complex.re ((↑(‖T v‖:ℝ):ℂ)^(2:ℕ))=_
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

lemma actual_projection_norm (P:HOp H) (hP:P^2=P) (hS:IsSelfAdjoint P) (v:H) :
    ‖P v‖≤‖v‖ := by
  have h1:star P*P=P:=by rw [hS.star_eq,←pow_two,hP]
  have h2:star (1-P)*(1-P)=1-P := by
    rw [star_sub,star_one,hS.star_eq]
    calc
      _=1-P-P+P*P:=by noncomm_ring
      _=1-P:=by rw [←pow_two,hP];abel
  have hI:=actual_square_inner P v
  rw [h1] at hI
  have hJ:=actual_square_inner (1-P) v
  rw [h2,_root_.sub_apply,_root_.one_apply_eq_self,inner_sub_right,Complex.sub_re] at hJ
  have hs:Complex.re ⟪v,v⟫_ℂ=‖v‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) v
  rw [hs] at hJ
  rw [hI] at hJ
  nlinarith [sq_nonneg ‖(1-P) v‖,norm_nonneg (P v),norm_nonneg v]

lemma actual_positive_quad (A:HOp H) (hA:0≤A) (v:H) :
    0≤Complex.re ⟪v,A v⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right v

lemma actual_positive_of_selfadj_quad (A:HOp H) (hS:IsSelfAdjoint A)
    (hA:∀v:H,0≤Complex.re ⟪v,A v⟫_ℂ) : 0≤A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  exact ⟨hS,fun v=>by
    change 0≤Complex.re ⟪A v,v⟫_ℂ
    have he:Complex.re ⟪A v,v⟫_ℂ=Complex.re ⟪v,A v⟫_ℂ:=inner_re_symm (𝕜:=ℂ) _ _
    rw [he]
    exact hA v⟩
end Generic

include ρ hDX hU hdis in
/-- Genuine semifiniteness of the actual localized trace on the entire
spatial group VN algebra. Finite-trace positive compressions are constructed
from genuine finite measure and finite orbit coordinate cuts; the trace bound
uses the actual tracial square theorem and their proved strong exhaustion. -/
theorem localizedTraceWeight_semifinite_square (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    ∃ Y:ℕ→OrbitOp (Γ:=Γ) D,
      (∀n,Y n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) ∧
      (∀n,0≤Y n ∧ Y n≤ star T*T ∧ localizedTraceWeight D hD (Y n)<∞) ∧
      (∀v,Tendsto (fun n=>Y n v) atTop (𝓝 ((star T*T) v))) ∧
      localizedTraceWeight D hD (star T*T)=⨆n,localizedTraceWeight D hD (Y n) := by
  let P:=orbitFiniteP (Γ:=Γ) D hD
  let V:ℕ→OrbitOp (Γ:=Γ) D:=fun n=>P n*T
  let Y:ℕ→OrbitOp (Γ:=Γ) D:=fun n=>star (V n)*V n
  have hV(n:ℕ):V n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (orbitFiniteP_mem D hD n) hT
  have hY(n:ℕ):Y n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (tensorVN_star_mem D hD ρ hDX hU hdis (V n) (hV n)) (hV n)
  have hYeq(n:ℕ):Y n=star T*(P n*T) := by
    unfold Y V
    rw [StarMul.star_mul,(orbitFiniteP_proj D hD n).2.star_eq,←mul_assoc, mul_assoc (star T) (P n) (P n),
      ←pow_two,(orbitFiniteP_proj D hD n).1,mul_assoc]
  have hLeQ(n:ℕ)(v:orbitHilbert (Γ:=Γ) D):Complex.re ⟪v,Y n v⟫_ℂ≤Complex.re ⟪v,(star T*T) v⟫_ℂ := by
    rw [show Y n=star (V n)*V n from rfl,actual_square_inner,actual_square_inner]
    change ‖P n (T v)‖^2≤‖T v‖^2
    exact pow_le_pow_left₀ (norm_nonneg _) (actual_projection_norm (P n)
      (orbitFiniteP_proj D hD n).1 (orbitFiniteP_proj D hD n).2 (T v)) 2
  have hLe(n:ℕ):Y n≤ star T*T := by
    rw [ContinuousLinearMap.le_def,←ContinuousLinearMap.nonneg_iff_isPositive]
    apply actual_positive_of_selfadj_quad
    · exact (IsSelfAdjoint.star_mul_self T).sub (IsSelfAdjoint.star_mul_self (V n))
    · intro v
      rw [_root_.sub_apply,inner_sub_right,Complex.sub_re]
      exact sub_nonneg.mpr (hLeQ n v)
  have hFinite(n:ℕ):localizedTraceWeight D hD (Y n)<∞ := by
    rw [show Y n=star (V n)*V n from rfl,localizedTraceWeight_tracial ρ D hD hDX hU hdis (V n) (hV n)]
    have hTraceLe:localizedTraceWeight D hD (V n*star (V n))≤
        localizedTraceWeight D hD (((‖T‖^2:ℝ):ℂ) • P n) := by
      apply localizedTraceWeight_mono D hD
      intro v
      rw [show V n*star (V n)=star (star (V n))*star (V n) by simp,actual_square_inner,
        _root_.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
      have hPs:star (P n)=P n:=(orbitFiniteP_proj D hD n).2.star_eq
      have hP2:star (P n)*P n=P n:=by rw [hPs,←pow_two];exact (orbitFiniteP_proj D hD n).1
      rw [←hP2,actual_square_inner]
      have he:star (V n) v=star T (P n v):=by
        unfold V
        rw [StarMul.star_mul,hPs]
        rfl
      rw [he]
      have hn:‖star T (P n v)‖≤‖T‖*‖P n v‖:=by
        have hnstar:‖star T‖=‖T‖:=(ContinuousLinearMap.adjoint.norm_map T)
        rw [←hnstar]
        exact (star T).le_opNorm (P n v)
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    apply hTraceLe.trans_lt
    rw [actual_real_smul_trace D hD _ (sq_nonneg _) (P n)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (orbitFiniteP_trace_finite D hD n)
  have hStrong(v:orbitHilbert (Γ:=Γ) D):Tendsto (fun n=>Y n v) atTop (𝓝 ((star T*T) v)) := by
    have hconv:=((star T).continuous.tendsto (T v)).comp (orbitFiniteP_strong D hD (T v))
    exact hconv.congr (fun n=>by change star T (P n (T v))=Y n v;rw [hYeq];rfl)
  refine ⟨Y,hY,fun n=>⟨star_mul_self_nonneg (V n),hLe n,hFinite n⟩,hStrong,?_⟩
  exact localizedTraceWeight_normal D hD atTop _ _ hLeQ hStrong

include ρ hDX hU hdis in
theorem localizedTraceWeight_semifinite (A:OrbitOp (Γ:=Γ) D)
    (hA:A∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) (hPos:0≤A) :
    ∃Y:ℕ→OrbitOp (Γ:=Γ) D,
      (∀n,Y n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) ∧
      (∀n,0≤Y n ∧ Y n≤A ∧ localizedTraceWeight D hD (Y n)<∞) ∧
      (∀v,Tendsto (fun n=>Y n v) atTop (𝓝 (A v))) ∧
      localizedTraceWeight D hD A=⨆n,localizedTraceWeight D hD (Y n) := by
  obtain ⟨T,hT,_,hEq⟩:=tensor_positive_sqrt (tensorUnitSet (Γ:=Γ) D hD) A hA hPos
  rw [←hEq]
  exact localizedTraceWeight_semifinite_square ρ D hD hDX hU hdis T hT

theorem localizedTraceWeight_faithful_positive (A:OrbitOp (Γ:=Γ) D)
    (hA:A∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) (hPos:0≤A)
    (hZero:localizedTraceWeight D hD A=0) : A=0 := by
  obtain ⟨T,hT,_,hEq⟩:=tensor_positive_sqrt (tensorUnitSet (Γ:=Γ) D hD) A hA hPos
  rw [←hEq] at hZero ⊢
  rw [localizedTraceWeight_faithful D hD T hT hZero,star_zero,zero_mul]

end
end R407

end

/-! ## R407.ActualOperatorJensen -/

@[expose] public section
namespace R407
open Filter MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- Explicit supporting affine line at any real m for |t|^p, p≥1.
Young's inequality gives the p>1 case including nonintegral powers. -/
lemma abs_rpow_affine_support {p:ℝ}(hp:1≤p)(m:ℝ):
    ∃a b:ℝ,a*m+b=|m|^p ∧ ∀t:ℝ,a*t+b≤|t|^p := by
  by_cases hp1 : p = 1
  · rw [hp1]
    by_cases hn : 0 ≤ m
    · exact ⟨1,0,by simp [abs_of_nonneg hn],fun t=>by simpa using le_abs_self t⟩
    · exact ⟨-1,0,by simp [abs_of_neg (lt_of_not_ge hn)],fun t=>by simpa using neg_le_abs t⟩
  have hp':1<p:=lt_of_le_of_ne hp (Ne.symm hp1)
  by_cases hm:m=0
  · refine ⟨0,0,?_,fun t=>?_⟩
    · simp [hm,Real.zero_rpow (by positivity: p≠0)]
    · simpa using Real.rpow_nonneg (abs_nonneg t) p
  let q:=p/(p-1)
  let c:ℝ:= if 0 ≤ m then Real.rpow |m| (p-1) else -(Real.rpow |m| (p-1))
  have hconj:p.HolderConjugate q:=(Real.holderConjugate_iff_eq_conjExponent hp').mpr rfl
  have hcp:|c|=|m|^(p-1) := by
    unfold c
    split <;> change |(_ : ℝ)| = _ <;> simp [Real.rpow_nonneg (abs_nonneg m) (p-1)]
  have hcm:c*m=|m|^p := by
    unfold c
    have hmpos : 0 < |m| := abs_pos.mpr hm
    have he : |m|^(p-1)*|m| = |m|^p := by
      calc
        |m|^(p-1)*|m| = |m|^(p-1)*|m|^(1:ℝ) := by rw [Real.rpow_one]
        _ = |m|^((p-1)+1) := (Real.rpow_add hmpos _ _).symm
        _ = |m|^p := by ring_nf
    split
    · rename_i hh
      simpa only [abs_of_nonneg hh] using! he
    · rename_i hh
      rw [neg_mul_comm,←abs_of_neg (lt_of_not_ge hh)]
      exact he
  have hpow : |c|^q = |m|^p := by
    rw [hcp,←Real.rpow_mul (abs_nonneg m)]
    have he:(p-1)*q=p:=by unfold q; have h : p-1≠0 := sub_ne_zero.mpr (ne_of_gt hp'); field_simp
    rw [he]
  refine ⟨p*c,-(p-1)*|m|^p,?_,fun t=>?_⟩
  · rw [mul_assoc,hcm];ring
  · have hh:=Real.young_inequality t c hconj
    rw [hpow] at hh
    have hq:0<q:=by unfold q; exact div_pos (zero_lt_one.trans hp') (sub_pos.mpr hp')
    have hr:0<p:=zero_lt_one.trans_le hp
    have hs:(p/q)=(p-1):=by unfold q; have h : p-1≠0 := sub_ne_zero.mpr (ne_of_gt hp'); field_simp
    have hh' : p*(t*c) ≤ p*(|t|^p/p+|m|^p/q):=mul_le_mul_of_nonneg_left hh hr.le
    have h1:p*(|t|^p/p+|m|^p/q)=|t|^p+(p-1)*|m|^p:=by
      rw [mul_add,show p*(|t|^p/p)=|t|^p by field_simp]
      rw [show p*(|m|^p/q)=p/q*|m|^p by ring,hs]
    rw [h1] at hh'
    linarith [show p*c*t=p*(t*c) by ring]

section Hilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar Jensen for the genuine vector state of any bounded selfadjoint
operator. No spectral measure model assumed: affine support + actual CFC
order suffice. -/
theorem actual_vector_Jensen (T:HOp H) (hT:IsSelfAdjoint T) (v:H) (hv:‖v‖=1)
    {p:ℝ}(hp:1≤p) :
    |Complex.re ⟪v,T v⟫_ℂ|^p≤Complex.re ⟪v,cfc (fun t:ℝ=>|t|^p) T v⟫_ℂ := by
  let m:=Complex.re ⟪v,T v⟫_ℂ
  obtain ⟨a,b,hEq,hle⟩:=abs_rpow_affine_support hp m
  have hAff:Continuous (fun t:ℝ=>a*t+b):=by fun_prop
  have hAbs:Continuous (fun t:ℝ=>|t|^p):=(Real.continuous_rpow_const (zero_le_one.trans hp)).comp continuous_abs
  have hCfcLe:cfc (fun t:ℝ=>a*t+b) T≤cfc (fun t:ℝ=>|t|^p) T :=
    (cfc_le_iff _ _ T hAff.continuousOn hAbs.continuousOn hT).mpr (fun t _=>hle t)
  have hCfcAff:cfc (fun t:ℝ=>a*t+b) T=(a:ℂ) • T+(b:ℂ) • (1:HOp H) := by
    rw [cfc_add_const b (fun t:ℝ=>a*t) T, cfc_const_mul_id a T hT]
    rfl
  rw [hCfcAff,ContinuousLinearMap.le_def,←ContinuousLinearMap.nonneg_iff_isPositive] at hCfcLe
  have hPos:=actual_positive_quad _ hCfcLe v
  rw [_root_.sub_apply,inner_sub_right,Complex.sub_re,_root_.add_apply,inner_add_right,Complex.add_re,
    _root_.smul_apply,_root_.smul_apply,_root_.one_apply_eq_self,
    inner_smul_right,inner_smul_right,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hPos
  have hv2:Complex.re ⟪v,v⟫_ℂ=1:=by rw [show Complex.re ⟪v,v⟫_ℂ=‖v‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) v,hv,one_pow]
  rw [hv2,mul_one] at hPos
  change |m|^p≤_
  exact hEq ▸ sub_nonneg.mp hPos
end Hilbert

end
end R407

end

/-! ## R407.ActualFiniteBlock -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E)

def localizedMatrixUnit (t s:Γ) : OrbitOp (Γ:=Γ) D :=
  orbitMatrixUnit D hD (fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val)
    ((measurable_const.indicator hE).comp measurable_subtype_coe) (by norm_num:0≤(1:ℝ))
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]) t s

lemma localizedMatrixUnit_ae (t s:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (localizedMatrixUnit D hD E hE t s f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈E∧p.1.2=t then f ((p.1.1,s),p.2) else 0 := by
  have he:=orbitMatrixUnit_ae D hD (fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val)
    ((measurable_const.indicator hE).comp measurable_subtype_coe) (by norm_num:0≤(1:ℝ))
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]) t s f
  filter_upwards [he] with p hp
  change localizedMatrixUnit D hD E hE t s f p=_ at hp
  rw [hp]
  by_cases h1:p.1.1.val∈E <;> by_cases h2:p.1.2=t <;> simp [h1,h2]

lemma localizedMatrixUnit_mem (t s:Γ) :
    localizedMatrixUnit D hD E hE t s∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.subset_centralizer_centralizer
  exact ⟨fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val,
    (measurable_const.indicator hE).comp measurable_subtype_coe,1,by norm_num,
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]),t,s,rfl⟩

/-- True matrix-unit multiplication in the spatial representation. -/
lemma localizedMatrixUnit_mul (t s u v:Γ) :
    localizedMatrixUnit D hD E hE t s*localizedMatrixUnit D hD E hE u v=
      if s=u then localizedMatrixUnit D hD E hE t v else 0 := by
  ext f
  let U:=localizedMatrixUnit (Γ:=Γ) D hD E hE u v
  let V:=localizedMatrixUnit D hD E hE t s
  have hs:∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      p.1.2=t → U f ((p.1.1,s),p.2)=
        if p.1.1.val∈E∧s=u then f ((p.1.1,v),p.2) else 0 := by
    have h:= (orbitShiftMap_preserving D hD (t*s⁻¹)).quasiMeasurePreserving.ae (localizedMatrixUnit_ae D hD E hE u v f)
    filter_upwards [h] with p hp hpt
    have hts:(t*s⁻¹)⁻¹*t=s:=by group
    simpa only [orbitShiftMap,hpt,hts] using hp
  by_cases hsu:s=u
  · rw [if_pos hsu]
    filter_upwards [localizedMatrixUnit_ae D hD E hE t s (U f),hs,
      localizedMatrixUnit_ae D hD E hE t v f] with p h1 h2 h3
    change V (U f) p=localizedMatrixUnit D hD E hE t v f p
    rw [h1,h3]
    by_cases hp:p.1.1.val∈E∧p.1.2=t
    · rw [if_pos hp,if_pos hp,h2 hp.2,if_pos ⟨hp.1,hsu⟩]
    · simp [hp]
  · rw [if_neg hsu,_root_.zero_apply]
    filter_upwards [localizedMatrixUnit_ae D hD E hE t s (U f),hs,
      Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p h1 h2 hz
    change V (U f) p=(0:orbitHilbert (Γ:=Γ) D) p
    rw [h1,hz]
    by_cases hp:p.1.1.val∈E∧p.1.2=t
    · rw [if_pos hp,h2 hp.2,if_neg (fun h=>hsu h.2)];rfl
    · simp [hp]

/-- True adjoint relation, proved by changing the counting/Haar Hilbert
variables with the measure-preserving orbit index shift. -/
lemma localizedMatrixUnit_star (t s:Γ) :
    star (localizedMatrixUnit D hD E hE t s)=localizedMatrixUnit D hD E hE s t := by
  let U:=localizedMatrixUnit (Γ:=Γ) D hD E hE t s
  let V:=localizedMatrixUnit D hD E hE s t
  change ContinuousLinearMap.adjoint U=V
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  let μ:=orbitProductMeasure (Γ:=Γ) D
  let R:=orbitShiftMap D (s*t⁻¹)
  have hR:=orbitShiftMap_preserving D hD (s*t⁻¹)
  let Q:((D×Γ)×Γ)≃ᵐ((D×Γ)×Γ):=
    {toFun:=R,invFun:=orbitShiftMap D (s*t⁻¹)⁻¹,
     left_inv:=by intro p;ext <;> simp [R,orbitShiftMap,mul_assoc],
     right_inv:=by intro p;ext <;> simp [R,orbitShiftMap,mul_assoc],
     measurable_toFun:=hR.measurable,
     measurable_invFun:=(orbitShiftMap_preserving D hD (s*t⁻¹)⁻¹).measurable}
  have hEmb:MeasurableEmbedding R:=Q.measurableEmbedding
  rw [←hR.integral_comp hEmb (fun p=>⟪U f p,g p⟫_ℂ)]
  apply integral_congr_ae
  have hU:=hR.quasiMeasurePreserving.ae (localizedMatrixUnit_ae D hD E hE t s f)
  filter_upwards [hU,localizedMatrixUnit_ae D hD E hE s t g] with p hp hq
  change ⟪U f (R p),g (R p)⟫_ℂ=⟪f p,V g p⟫_ℂ
  rw [hp,hq]
  have hts:(s*t⁻¹)⁻¹*s=t:=by group
  have hlabel:((s*t⁻¹)⁻¹*p.1.2=t)↔p.1.2=s := by
    constructor
    · intro h
      have hh:=congrArg (fun a:Γ=>(s*t⁻¹)*a) h
      simpa [mul_assoc] using hh
    · rintro rfl
      exact hts
  change ⟪(if p.1.1.val∈E∧(s*t⁻¹)⁻¹*p.1.2=t then f ((p.1.1,s),p.2) else 0),
    g ((p.1.1,(s*t⁻¹)⁻¹*p.1.2),p.2)⟫_ℂ=
    ⟪f p,(if p.1.1.val∈E∧p.1.2=s then g ((p.1.1,t),p.2) else 0)⟫_ℂ
  rw [hlabel]
  by_cases hx:p.1.1.val∈E∧p.1.2=s
  · rw [if_pos hx,if_pos hx,hx.2,hts]
    have he:((p.1.1,s),p.2)=p:=Prod.ext (Prod.ext rfl hx.2.symm) rfl
    rw [he]
  · simp only [if_neg hx,inner_zero_right,inner_zero_left]

variable {I:Type*} [Fintype I] (ι:I↪Γ)
def finiteBlockOp (A:Matrix I I ℂ) : OrbitOp (Γ:=Γ) D :=
  ∑i:I,∑j:I,A i j • localizedMatrixUnit D hD E hE (ι i) (ι j)

lemma finiteBlockOp_add (A B:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι (A+B)=finiteBlockOp D hD E hE ι A+finiteBlockOp D hD E hE ι B := by
  unfold finiteBlockOp
  have he (i j:I) : ((A+B) i j) • localizedMatrixUnit D hD E hE (ι i) (ι j) =
      A i j • localizedMatrixUnit D hD E hE (ι i) (ι j) +
      B i j • localizedMatrixUnit D hD E hE (ι i) (ι j) := by
    change (A i j + B i j) • localizedMatrixUnit D hD E hE (ι i) (ι j) = _
    exact add_smul (A i j) (B i j) (localizedMatrixUnit D hD E hE (ι i) (ι j))
  simp_rw [he,Finset.sum_add_distrib]
lemma finiteBlockOp_zero : finiteBlockOp D hD E hE ι 0=0 := by
  unfold finiteBlockOp
  have he (i j:I) : ((0:Matrix I I ℂ) i j) • localizedMatrixUnit D hD E hE (ι i) (ι j) =
      (0 : OrbitOp (Γ:=Γ) D) := by
    change (0:ℂ) • localizedMatrixUnit D hD E hE (ι i) (ι j) = _
    exact zero_smul ℂ (localizedMatrixUnit D hD E hE (ι i) (ι j))
  simp_rw [he,Finset.sum_const_zero]
lemma finiteBlockOp_smul (c:ℂ) (A:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι (c • A)=c • finiteBlockOp D hD E hE ι A := by
  simp only [finiteBlockOp,Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
lemma finiteBlockOp_star (A:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι (star A)=star (finiteBlockOp D hD E hE ι A) := by
  unfold finiteBlockOp
  have he (i j:I) : star (A i j • localizedMatrixUnit D hD E hE (ι i) (ι j)) =
      star (A i j) • localizedMatrixUnit D hD E hE (ι j) (ι i) :=
    (StarModule.star_smul _ _).trans (congrArg (fun U : OrbitOp (Γ:=Γ) D => star (A i j) • U)
      (localizedMatrixUnit_star D hD E hE (ι i) (ι j)))
  simp only [Matrix.star_apply]
  let V : I → I → OrbitOp (Γ:=Γ) D := fun i j => A i j • localizedMatrixUnit D hD E hE (ι i) (ι j)
  have hs : star (∑ i:I, ∑ j:I, V i j) = ∑ i:I, star (∑ j:I, V i j) := star_sum Finset.univ (fun i:I => ∑ j:I, V i j)
  have ht (i:I) : star (∑ j:I, V i j) = ∑ j:I, star (V i j) := star_sum Finset.univ (V i)
  change (∑ i:I,∑ j:I,star (A j i) • localizedMatrixUnit D hD E hE (ι i) (ι j)) =
    star (∑ i:I, ∑ j:I, V i j)
  rw [hs]
  simp_rw [ht]
  change _ = ∑ i:I, ∑ j:I, star (A i j • localizedMatrixUnit D hD E hE (ι i) (ι j))
  simp_rw [he]
  rw [Finset.sum_comm]
lemma finiteBlockOp_mul (A B:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι (A*B)=
      finiteBlockOp D hD E hE ι A * finiteBlockOp D hD E hE ι B := by
  classical
  let U:=localizedMatrixUnit (Γ:=Γ) D hD E hE
  have hUnit(i j:I):U (ι i) (ι j)*finiteBlockOp D hD E hE ι B=
      ∑l:I,B j l • U (ι i) (ι l) := by
    unfold finiteBlockOp
    simp only [Finset.mul_sum,mul_smul_comm]
    change (∑k:I,∑l:I,B k l • (localizedMatrixUnit D hD E hE (ι i) (ι j)*
       localizedMatrixUnit D hD E hE (ι k) (ι l)))=_
    simp only [localizedMatrixUnit_mul, ι.injective.eq_iff,smul_ite,_root_.smul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_eq_single j]
    · simp [U]
    · intro k hk hne
      simp only [if_neg (Ne.symm hne)]
      exact smul_zero (A := OrbitOp (Γ:=Γ) D) (B k l)
    · simp
  symm
  calc
    _=∑i:I,∑j:I,A i j • (U (ι i) (ι j)*finiteBlockOp D hD E hE ι B):=by
      unfold finiteBlockOp
      simp only [Finset.sum_mul,smul_mul_assoc,U]
    _=∑i:I,∑j:I,∑l:I,(A i j*B j l) • U (ι i) (ι l):=by
      simp_rw [hUnit,Finset.smul_sum,smul_smul]
    _=finiteBlockOp D hD E hE ι (A*B):=by
      unfold finiteBlockOp
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j hj
      have he : ((∑ k:I, A i k * B k j) : ℂ) • localizedMatrixUnit D hD E hE (ι i) (ι j) =
          ∑ k:I, (A i k * B k j) • localizedMatrixUnit D hD E hE (ι i) (ι j) := Finset.sum_smul (s:=Finset.univ) (f:=fun k:I => A i k * B k j) (x:=localizedMatrixUnit D hD E hE (ι i) (ι j))
      exact he.symm

/-- Actual finite matrix *-representation (not normalized, not unital;
the image of the identity is the finite corner projection). -/
def finiteBlockHom : Matrix I I ℂ →⋆ₙₐ[ℂ] OrbitOp (Γ:=Γ) D where
  toFun := finiteBlockOp D hD E hE ι
  map_zero' := finiteBlockOp_zero D hD E hE ι
  map_add' := finiteBlockOp_add D hD E hE ι
  map_mul' := finiteBlockOp_mul D hD E hE ι
  map_smul' := finiteBlockOp_smul D hD E hE ι
  map_star' := finiteBlockOp_star D hD E hE ι

end
end R407

end
