module
public import R532.ActualCFJLZTubeSupportRadius

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

def cfjlzOutsideHeavy (T:BetaFrequencyTree)(D:Finset FrequencyNode):Finset ℕ:=
  T.freqKeys.filter (fun i=>∀I∈D,T.freq i∉T.nodeInterval I)

def cfjlzFreeKeys (T:BetaFrequencyTree)(D:Finset FrequencyNode)(P:FrequencyNode):Finset ℕ:=
  (cfjlzOutsideHeavy T D).filter (fun i=>T.freq i∈T.nodeInterval P)

def cfjlzSmallFrequency (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(W V ω₀:ℝ)(φ:ℝ→ℝ)
    (D:Finset FrequencyNode)(P:FrequencyNode)(z₀:Plane)(ξ:ℝ):ℂ:=
  ∑i∈cfjlzFreeKeys T D P,∑l∈cfjlzRetainedAt o T W V ω₀ φ i z₀,cfjlzTubeFrequency T h W i l ξ

theorem cfjlzSmallFrequency_smooth (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(W V ω₀:ℝ)(φ:ℝ→ℝ)
    (D:Finset FrequencyNode)(P:FrequencyNode)(z₀:Plane):
    ContDiff ℝ ∞ (cfjlzSmallFrequency o T h W V ω₀ φ D P z₀):=by
  unfold cfjlzSmallFrequency
  apply ContDiff.sum
  intro i hi
  exact ContDiff.sum (fun l hl=>cfjlzTubeFrequency_smooth T h W i l)

theorem cfjlzSmallFrequency_support (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(W V ω₀ a:ℝ)(φ:ℝ→ℝ)
    (hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)
    (D:Finset FrequencyNode)(P:FrequencyNode)(z₀:Plane):
    Function.support (cfjlzSmallFrequency o T h W V ω₀ φ D P z₀)⊆Icc (-a-3/T.H) (a+3/T.H):=by
  intro ξ hξ
  by_contra! H
  apply hξ
  unfold cfjlzSmallFrequency
  exact Finset.sum_eq_zero (fun i _=>Finset.sum_eq_zero (fun l _=>by
    by_contra! H'
    exact H (cfjlzTubeFrequency_original_support T h W a hSupp i l H')))

theorem cfjlzSmallFrequency_memLp (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(W V ω₀ a:ℝ)(φ:ℝ→ℝ)
    (hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)
    (D:Finset FrequencyNode)(P:FrequencyNode)(z₀:Plane):
    MemLp (cfjlzSmallFrequency o T h W V ω₀ φ D P z₀) 2 volume:=by
  let f:=cfjlzSmallFrequency o T h W V ω₀ φ D P z₀
  have hc:Continuous f:=(cfjlzSmallFrequency_smooth o T h W V ω₀ φ D P z₀).continuous
  have hS:HasCompactSupport f:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (cfjlzSmallFrequency_support o T h W V ω₀ a φ hSupp D P z₀)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun ξ hx=>cfjlzSmallFrequency_support o T h W V ω₀ a φ hSupp D P z₀ (fun he=>hx (by simp [f,he]))))

theorem cfjlzSmallFrequency_energy (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ){W:ℝ}(hW:0<W)
    (V ω₀:ℝ)(φ:ℝ→ℝ)(D:Finset FrequencyNode)(P:FrequencyNode)(z₀:Plane):
    (∫ξ,‖cfjlzSmallFrequency o T h W V ω₀ φ D P z₀ ξ‖^2)≤
      20*∑i∈cfjlzFreeKeys T D P,cfjlzRetainedMass o T h W V ω₀ φ i z₀:=
  cfjlzTube_overlap_energy T h W hW (cfjlzFreeKeys T D P) (fun i=>cfjlzRetainedAt o T W V ω₀ φ i z₀)

theorem cfjlzFreeKeys_count (T:BetaFrequencyTree)(D:Finset FrequencyNode)(i:ℕ):
    ((T.nodes.filter (fun P=>i∈cfjlzFreeKeys T D P)).card)≤T.depth+1:=by
  let F:=T.nodes.filter (fun P=>i∈cfjlzFreeKeys T D P)
  rw [←Finset.card_range (T.depth+1)]
  apply Finset.card_le_card_of_injOn (fun P:FrequencyNode=>P.1) (s:=F) (t:=Finset.range (T.depth+1))
  · intro P hP
    have H:=((T.nodes_mem_iff P).mp (Finset.mem_filter.mp hP).1).1
    change P.1∈Finset.range (T.depth+1)
    exact Finset.mem_range.mpr (by omega)
  · intro P hP Q hQ hEq
    change P.1=Q.1 at hEq
    have hp:(T.freq i)∈T.nodeInterval P:=(Finset.mem_filter.mp (Finset.mem_filter.mp hP).2).2
    have hq:(T.freq i)∈T.nodeInterval Q:=(Finset.mem_filter.mp (Finset.mem_filter.mp hQ).2).2
    apply Prod.ext hEq
    by_contra! H
    have hd:=T.node_disjoint_sameLevel (r:=P.1) H
    change T.freq i∈T.interval Q.1 Q.2 at hq
    rw [←hEq] at hq
    exact Set.disjoint_left.mp hd hp hq

theorem cfjlzSmallFrequency_all_energy (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ){W:ℝ}(hW:0<W)
    (V ω₀:ℝ)(φ:ℝ→ℝ)(D:Finset FrequencyNode)(z₀:Plane):
    (∑P∈T.nodes,∫ξ,‖cfjlzSmallFrequency o T h W V ω₀ φ D P z₀ ξ‖^2)≤
      20*(T.depth+1:ℝ)*∑i∈cfjlzOutsideHeavy T D,cfjlzRetainedMass o T h W V ω₀ φ i z₀:=by
  let e:=fun i=>cfjlzRetainedMass o T h W V ω₀ φ i z₀
  let S:=cfjlzOutsideHeavy T D
  calc
    _≤∑P∈T.nodes,20*∑i∈cfjlzFreeKeys T D P,e i:=Finset.sum_le_sum (fun P _=>cfjlzSmallFrequency_energy o T h hW V ω₀ φ D P z₀)
    _=20*∑P∈T.nodes,∑i∈S,if T.freq i∈T.nodeInterval P then e i else 0:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P hP
      rw [cfjlzFreeKeys,Finset.sum_filter]
    _=20*∑i∈S,∑P∈T.nodes,if T.freq i∈T.nodeInterval P then e i else 0:=by rw [Finset.sum_comm]
    _≤20*∑i∈S,(T.depth+1:ℝ)*e i:=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i hi
      rw [←Finset.sum_filter]
      have hEq:T.nodes.filter (fun P=>T.freq i∈T.nodeInterval P)=T.nodes.filter (fun P=>i∈cfjlzFreeKeys T D P):=by
        ext P
        simp [cfjlzFreeKeys,S] at hi ⊢
        aesop
      rw [hEq,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cfjlzFreeKeys_count T D i) (cfjlzRetainedMass_nonneg _ _ _ _ _ _ _ _ _)
    _=_:=by rw [←Finset.mul_sum];ring

theorem cfjlzOutsideHeavy_mass_le_root (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ){W:ℝ}(hW:0<W)
    (V ω₀:ℝ)(φ:ℝ→ℝ)(β Λ κ:ℝ)(hΛ:0<Λ)(hκ:0<κ)(hH:1<T.H)(z:Plane):
    let e:=cfjlzRetainedMass o T h W V ω₀ φ
    let D:=firstHeavyNodes T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ (T.H^(-κ)) z
    ∑i∈cfjlzOutsideHeavy T D,e i z≤betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ T.depth 0 z:=by
  dsimp only
  let e:=cfjlzRetainedMass o T h W V ω₀ φ
  let D:=firstHeavyNodes T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ (T.H^(-κ)) z
  have hneg:=Real.rpow_lt_one_of_one_lt_of_neg hH (show -κ<0 by linarith)
  have he:∀i∈T.freqKeys,∀z,0≤e i z:=fun i _ z=>cfjlzRetainedMass_nonneg _ _ _ _ _ _ _ _ _
  have hm:∀i∈T.freqKeys,Measurable (e i):=fun i _=>cfjlzRetainedMass_measurable o T h hW V ω₀ φ i
  have hf:=betaTree_redistribution T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ hΛ.le he hm (fun _ hi=>T.freqLeaf_valid hi)
  calc
    _=∑i∈cfjlzOutsideHeavy T D,betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ i z:=by
      apply Finset.sum_congr rfl
      intro i hi
      have hi':=Finset.mem_filter.mp hi
      have hOut:∀I∈D,BetaFrequencyTree.freqLeaf i∉T.block I.1 I.2:=by
        intro I hI hB
        have hValid:=((T.nodes_mem_iff I).mp (Finset.mem_filter.mp hI).1).1
        exact hi'.2 I hI ((T.freq_mem_interval_iff hValid I.2 i).mpr hB)
      exact (firstHeavy_outside_final T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ (T.H^(-κ)) hΛ hneg he z i hi'.1 (T.freqLeaf_valid hi'.1) hOut).symm
    _≤∑i∈T.freqKeys,betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ i z:=Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun i hi _=>(hf.1 i hi).2 z |>.1)
    _=_:=hf.2.1 z

end R532.CFJLZSelection
