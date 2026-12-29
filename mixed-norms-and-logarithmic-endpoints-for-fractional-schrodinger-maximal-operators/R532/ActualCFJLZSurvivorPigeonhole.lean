module
public import R532.ActualCFJLZSurvivorGroups

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem finite_cover_mass_class {ι X:Type*}[MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]
    (B:Set X)(hB:0<μ.real B)(F:Finset ι)(C:ι → Set X)(hCov:B⊆⋃i∈F,C i):
    ∃i∈F,μ.real B/(F.card:ℝ) ≤ μ.real (C i):=by
  have H:μ.real B ≤ ∑i∈F,μ.real (C i):=
    (measureReal_mono hCov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hF:F.Nonempty:=by
    by_contra! h
    rw [h,Finset.sum_empty] at H
    linarith
  have hp:0<(F.card:ℝ):=by exact_mod_cast hF.card_pos
  by_contra! h
  have hh:=Finset.sum_lt_sum_of_nonempty hF h
  rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne'] at hh
  exact (not_lt_of_ge H) hh

/-- Measurable actual (2.17) group and cardinality class. We do not
select a new independent frequency roster at any point. -/
theorem survivor_group_cardinality_class (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)
    (μ:Measure Plane)[IsFiniteMeasure μ](B:Set Plane)(hB:MeasurableSet B)(hB0:0<μ.real B)
    (D:Plane → Finset FrequencyNode)(hD:∀z,D z⊆T.nodes)
    (hDM:∀I∈T.nodes,MeasurableSet {z|I∈D z})
    (A:FrequencyNode → Plane → ℝ)(hAM:∀I,Measurable (A I))(hA:∀I z,0 ≤ A I z)
    {q R:ℝ}(hq:0<q)(hR:0<R)(J N:ℕ)(hN:T.Hnat<2^N)
    (hUp:∀z∈B,∀I∈D z,A I z<q*2^J)
    (hSum:∀z∈B,(D z).card*q+R ≤
      ∑I∈T.uncoveredBad (θ:=θ) (η:=η) hK J (D z) (fun I=>A I z) q,A I z):
    ∃g∈T.groupRoster J,∃l<N,∃B'⊆B,MeasurableSet B' ∧
      let U:ℝ:=2^l
      let a₁:=q*2^g.2.1
      let G:=fun z=>T.survivingGroup (θ:=θ) (η:=η) hK (D z) (fun I=>A I z) q g
      μ.real B / (((T.groupRoster J).card:ℝ)*N) ≤ μ.real B' ∧
      R ≤ 4*((T.groupRoster J).card:ℝ)*U*a₁ ∧
      (∀z∈B', U ≤ (G z).card∧((G z).card:ℝ) ≤ 2*U) ∧
      (∀z,∀I∈G z,I∈D z∧I.1=g.1∧I.2%25=g.2.2∧a₁≤A I z∧A I z<2*a₁) ∧
      (∀I,MeasurableSet {z|I∈G z}) :=by
  let F:=T.groupRoster J
  let G:=fun g z=>T.survivingGroup (θ:=θ) (η:=η) hK (D z) (fun I=>A I z) q g
  let a:=fun g:GroupIndex=>q*2^g.2.1
  have hValid (z):∀I∈D z,T.validNode I:=fun I hI=>(T.nodes_mem_iff I).mp (hD z hI)
  have hSub (g z):G g z⊆actualFrequencyGroup (D z) (fun I=>A I z) q g:=
    T.survivingGroup_subset hK _ (hValid z) _ _ _
  have hM (g I):MeasurableSet {z|I∈G g z}:=survivingGroup_measurable T hK D hD hDM A hAM q g I
  have hBig (z:Plane)(hz:z∈B):R ≤ ∑g∈F,((G g z).card:ℝ)*(2*a g):=by
    have H:=uncoveredBad_sum_le T (θ:=θ) (η:=η) hK J (D z) (hValid z) (fun I=>A I z) hq (fun I=>hA I z) (hUp z hz)
    have htot:R ≤ ∑g∈F,∑I∈G g z,A I z:=by
      linarith only [hSum z hz,H]
    exact htot.trans (Finset.sum_le_sum (fun g hg=>by
      calc
        _ ≤ ∑I∈G g z,2*a g:=Finset.sum_le_sum (fun I hI=>by
          have H: A I z<q*2^(g.2.1+1):=(Finset.mem_filter.mp (hSub g z hI)).2.2.2.2
          rw [pow_succ] at H
          unfold a
          linarith)
        _=_:=by simp))
  let C:=fun p:GroupIndex×ℕ=>B ∩ {z|R ≤ 4*(F.card:ℝ)*(2:ℝ)^p.2*a p.1 ∧
    2^p.2 ≤ (G p.1 z).card ∧ (G p.1 z).card<2^(p.2+1)}
  let S:=F×ˢFinset.range N
  have hCov:B⊆⋃p∈S,C p:=by
    intro z hz
    have hg:∃g∈F,R ≤ (F.card:ℝ)*((G g z).card:ℝ)*(2*a g):=by
      by_contra! h
      have hF:F.Nonempty:=by
        by_contra! hF
        have H:=hBig z hz
        rw [hF,Finset.sum_empty] at H
        linarith
      have hp:0<(F.card:ℝ):=by exact_mod_cast hF.card_pos
      have hh:∀g∈F,((G g z).card:ℝ)*(2*a g)<R/(F.card:ℝ):=fun g hg=>
        (lt_div_iff₀ hp).mpr (by linarith only [h g hg])
      have hh':=Finset.sum_lt_sum_of_nonempty hF hh
      rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne'] at hh'
      exact (not_lt_of_ge (hBig z hz)) hh'
    obtain ⟨g,hg,hGood⟩:=hg
    have hCard:0<(G g z).card:=by
      by_contra! h
      rw [show (G g z).card=0 by omega] at hGood
      simp at hGood
      linarith
    have hCard':(G g z).card<2^N:=(Finset.card_le_card (hSub g z)).trans_lt
      ((actualFrequencyGroup_card (D z) (hValid z) _ _ g).trans_lt hN)
    obtain ⟨l,hl,hl₁,hl₂⟩:=dyadic_bin_exists (q:=1) (x:=((G g z).card:ℝ)) (by norm_num)
      (by exact_mod_cast hCard) N (by simpa using (show ((G g z).card:ℝ)<(2:ℝ)^N by exact_mod_cast hCard'))
    have hl₁':2^l≤(G g z).card:=by exact_mod_cast (show (2:ℝ)^l≤((G g z).card:ℝ) by simpa using hl₁)
    have hl₂':(G g z).card<2^(l+1):=by exact_mod_cast (show ((G g z).card:ℝ)<(2:ℝ)^(l+1) by simpa using hl₂)
    have hUpper:((G g z).card:ℝ) ≤ 2*(2:ℝ)^l:=by
      have H:((G g z).card:ℝ) ≤ (2:ℝ)^(l+1):=by exact_mod_cast hl₂'.le
      simpa only [pow_succ,mul_comm] using H
    have hh:R ≤ 4*(F.card:ℝ)*(2:ℝ)^l*a g:=by
      apply hGood.trans
      calc
        _ ≤ (F.card:ℝ)*(2*(2:ℝ)^l)*(2*a g):=by gcongr
        _=_:=by ring
    exact Set.mem_iUnion₂.mpr ⟨(g,l),Finset.mem_product.mpr ⟨hg,Finset.mem_range.mpr hl⟩,hz,hh,hl₁',hl₂'⟩
  obtain ⟨⟨g,l⟩,hp,hmass⟩:=finite_cover_mass_class μ B hB0 S C hCov
  have hg: g∈F:=(Finset.mem_product.mp hp).1
  have hl: l<N:=Finset.mem_range.mp (Finset.mem_product.mp hp).2
  have hm:μ.real B / ((F.card:ℝ)*N) ≤ μ.real (C (g,l)):=by
    simpa [S,Finset.card_product,Finset.card_range] using hmass
  have hS0:0<S.card:=Finset.card_pos.mpr ⟨_,hp⟩
  have hm0:0<μ.real (C (g,l)):=(div_pos hB0 (by exact_mod_cast hS0)).trans_le hmass
  have hNe:(C (g,l)).Nonempty:=by
    by_contra! H
    rw [H] at hm0
    simp at hm0
  obtain ⟨z₀,hz₀⟩:=hNe
  refine ⟨g,hg,l,hl,C (g,l),inter_subset_left,?_,hm,hz₀.2.1,?_,?_,hM g⟩
  · apply hB.inter
    exact finiteChoice_property_measurable T.nodes (G g)
      (fun z=>(hSub g z).trans ((Finset.filter_subset _ _).trans (hD z))) (fun I _=>hM g I)
      (fun X=>R ≤ 4*(F.card:ℝ)*(2:ℝ)^l*a g ∧2^l ≤ X.card∧X.card<2^(l+1))
  · intro z hz
    refine ⟨by exact_mod_cast hz.2.2.1,?_⟩
    have H:((G g z).card:ℝ) ≤ (2:ℝ)^(l+1):=by exact_mod_cast hz.2.2.2.le
    simpa [pow_succ,mul_comm] using H
  · intro z I hI
    have H:=Finset.mem_filter.mp (hSub g z hI)
    refine ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,?_⟩
    have H':=H.2.2.2.2
    rw [pow_succ] at H'
    linarith only [H']

end R532.CFJLZSelection
