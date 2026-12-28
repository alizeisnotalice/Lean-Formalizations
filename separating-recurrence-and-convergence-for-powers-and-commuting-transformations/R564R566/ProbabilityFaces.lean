module
public import R564R566.SymbolicLimit
@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction
open MeasureTheory Set TopologicalSpace
namespace PTZ.R564R566

variable {X:Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]

def probMixture (t:ℝ) (μ ν η:ProbabilityMeasure X) : Prop :=
    (μ:Measure X)=ENNReal.ofReal t • (ν:Measure X)+ENNReal.ofReal (1-t) • (η:Measure X)

def probFace (S T:Set (ProbabilityMeasure X)) : Prop :=
    T⊆S ∧ ∀ μ∈T,∀ ν∈S,∀ η∈S,∀ t:ℝ,0 < t→t < 1→probMixture t μ ν η→ν∈T ∧ η∈T

theorem probFace_refl (S:Set (ProbabilityMeasure X)) : probFace S S := ⟨Subset.rfl,fun _ _ _ hν _ hη _ _ _ _=>⟨hν,hη⟩⟩

theorem probFace_trans {S T U:Set (ProbabilityMeasure X)} (hT:probFace S T) (hU:probFace T U) :
    probFace S U := by
  refine ⟨hU.1.trans hT.1,?_⟩
  intro μ hμ ν hν η hη t ht ht1 hm
  have H:=hT.2 μ (hU.1 hμ) ν hν η hη t ht ht1 hm
  exact hU.2 μ hμ ν H.1 η H.2 t ht ht1 hm

theorem probMixture_integral {t:ℝ} (ht:0≤t) (ht1:t≤1) {μ ν η:ProbabilityMeasure X}
    (h:probMixture t μ ν η) (f:X→ᵇℝ) :
    (∫ x,f x ∂(μ:Measure X))=t*(∫ x,f x ∂(ν:Measure X))+(1-t)*(∫ x,f x ∂(η:Measure X)) := by
  change (μ:Measure X)=_ at h
  rw [h]
  have hν : Integrable f (ν:Measure X) := f.integrable _
  have hη : Integrable f (η:Measure X) := f.integrable _
  rw [integral_add_measure (hν.smul_measure (by simp)) (hη.smul_measure (by simp)),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]
  rfl

def probe (f:X→ᵇℝ) (μ:ProbabilityMeasure X) : ℝ := ∫x,f x ∂(μ:Measure X)

theorem probe_continuous (f:X→ᵇℝ) : Continuous (probe f) :=
    ProbabilityMeasure.continuous_integral f

theorem probe_separates {μ ν:ProbabilityMeasure X} (hne:μ≠ν) :
    ∃ f:X→ᵇℝ,probe f μ≠probe f ν := by
  by_contra! h
  apply hne
  have he : (μ:Measure X)=(ν:Measure X) := ext_of_forall_integral_eq_of_IsFiniteMeasure h
  exact Subtype.ext he

def probMaximizers (S:Set (ProbabilityMeasure X)) (f:X→ᵇℝ) (c:ℝ) :
    Set (ProbabilityMeasure X) := S ∩ {μ | probe f μ=c}

theorem probMaximizers_face {S:Set (ProbabilityMeasure X)} {f:X→ᵇℝ} {c:ℝ}
    (hc:∀ μ∈S,probe f μ≤c) : probFace S (probMaximizers S f c) := by
  refine ⟨inter_subset_left,?_⟩
  intro μ hμ ν hν η hη t ht ht1 hm
  obtain ⟨hμ,hmc⟩ := hμ
  have hM:=probMixture_integral ht.le ht1.le hm f
  change probe f μ=t*probe f ν+(1-t)*probe f η at hM
  change probe f μ=c at hmc
  have hv:=hc ν hν
  have he:=hc η hη
  have hv' : probe f ν=c := by
    by_contra hn
    have hlt:=lt_of_le_of_ne hv hn
    have hlt' := mul_lt_mul_of_pos_left hlt ht
    have hle := mul_le_mul_of_nonneg_left he (by linarith : 0≤1-t)
    nlinarith
  have he' : probe f η=c := by
    rw [hmc,hv'] at hM
    have hp : 0<1-t := by linarith
    by_contra hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne he hn) hp
    nlinarith
  exact ⟨⟨hν,hv'⟩,⟨hη,he'⟩⟩

theorem probMaximizers_closed {S:Set (ProbabilityMeasure X)} (hS:IsClosed S) (f:X→ᵇℝ) (c:ℝ) :
    IsClosed (probMaximizers S f c) := hS.inter (isClosed_eq (probe_continuous f) continuous_const)

theorem probFace_extreme {S T:Set (ProbabilityMeasure X)}
    (hS:IsClosed S) (hT:IsClosed T) (hTne:T.Nonempty) (hFace:probFace S T) :
    ∃ μ∈T,∀ ν∈S,∀ η∈S,∀ t:ℝ,0 < t→t < 1→probMixture t μ ν η→ν=μ ∧ η=μ := by
  classical
  let F : Set (Set (ProbabilityMeasure X)) := {U | U.Nonempty ∧ IsClosed U ∧ probFace S U}
  have hF : T∈F := ⟨hTne,hT,hFace⟩
  have hChainProof : ∀ c⊆F, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb∈F,∀ U∈c,lb⊆U := by
    intro c hc hChain hne
    let U := ⋂₀ c
    have hne' : Nonempty (↥c) := hne.to_subtype
    have hUn : U.Nonempty := by
      apply IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      · intro A hA B hB
        obtain hAB|hBA := hChain.total hA hB
        · exact ⟨A,hA,Subset.rfl,hAB⟩
        · exact ⟨B,hB,hBA,Subset.rfl⟩
      · exact fun A hA=>(hc hA).1
      · exact fun A hA=>(hc hA).2.1.isCompact
      · exact fun A hA=>(hc hA).2.1
    have hUc : IsClosed U := isClosed_sInter fun A hA=>(hc hA).2.1
    have hUF : probFace S U := by
      refine ⟨?_,?_⟩
      · obtain ⟨A,hA⟩:=hne
        exact (sInter_subset_of_mem hA).trans (hc hA).2.2.1
      · intro μ hμ ν hν η hη t ht ht1 hm
        constructor <;> apply mem_sInter.mpr <;> intro A hA
        · exact ((hc hA).2.2.2 μ (mem_sInter.mp hμ A hA) ν hν η hη t ht ht1 hm).1
        · exact ((hc hA).2.2.2 μ (mem_sInter.mp hμ A hA) ν hν η hη t ht ht1 hm).2
    exact ⟨U,⟨hUn,hUc,hUF⟩,fun A hA=>sInter_subset_of_mem hA⟩

  obtain ⟨U,hUT,hU⟩ := zorn_superset_nonempty F hChainProof T hF
  have hUn := hU.prop.1
  obtain ⟨μ,hμ⟩ := hUn
  have hUnique : ∀ ν∈U,ν=μ := by
    intro ν hν
    by_contra hne
    obtain ⟨f,hf⟩ := probe_separates hne
    let g := if probe f μ < probe f ν then f else -f
    have hlt : probe g μ < probe g ν := by
      dsimp [g]; split
      · assumption
      · have he := lt_of_le_of_ne (le_of_not_gt ‹¬probe f μ < probe f ν›) hf
        change probe f ν < probe f μ at he
        simp [probe,integral_neg] at he ⊢
        linarith
    obtain ⟨z,hz,hmax⟩ := (hU.prop.2.1.isCompact).exists_isMaxOn ⟨μ,hμ⟩ (probe_continuous g).continuousOn
    let V := probMaximizers U g (probe g z)
    have hVne : V.Nonempty := ⟨z,hz,rfl⟩
    have hVc : IsClosed V := probMaximizers_closed hU.prop.2.1 g _
    have hVface : probFace S V := probFace_trans hU.prop.2.2 (probMaximizers_face fun y hy=>hmax hy)
    have hV : V∈F := ⟨hVne,hVc,hVface⟩
    have heq := hU.eq_of_ge hV (show V⊆U from inter_subset_left)
    have hμV : μ∈V := heq ▸ hμ
    have hμmax : probe g μ=probe g z := hμV.2
    exact (not_le_of_gt hlt) (hμmax ▸ hmax hν)
  refine ⟨μ,hUT hμ,?_⟩
  intro ν hν η hη t ht ht1 hm
  have hh := hU.prop.2.2.2 μ hμ ν hν η hη t ht ht1 hm
  exact ⟨hUnique ν hh.1,hUnique η hh.2⟩

end PTZ.R564R566
