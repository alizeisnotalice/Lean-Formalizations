module
public import R532.ActualCFJLZDyadicMass

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal

def dyadicGoodSet {ι X:Type*}(B:Set X)(S:Finset ι)(a:ι→X→ℝ)(q R:ℝ)(J j k:ℕ):Set X :=
  B ∩ {z| R/J ≤ ∑i∈dyadicMassClass S a q j z,a i z ∧
    2^k ≤ (dyadicMassClass S a q j z).card ∧
    (dyadicMassClass S a q j z).card < 2^(k+1)}

theorem dyadicGoodSet_measurable {ι X:Type*}[MeasurableSpace X]
    (B:Set X)(hB:MeasurableSet B)(S:Finset ι)(a:ι→X→ℝ)(ha:∀i∈S,Measurable (a i))
    (q R:ℝ)(J j k:ℕ):
    MeasurableSet (dyadicGoodSet B S a q R J j k):=by
  apply hB.inter
  exact (measurableSet_le measurable_const (dyadicMassClass_sum_measurable S a ha q j)).inter
    ((measurableSet_le measurable_const (dyadicMassClass_card_measurable S a ha q j)).inter
      (measurableSet_lt (dyadicMassClass_card_measurable S a ha q j) measurable_const))

/-- Actual dyadic mass and dyadic cardinality pigeonhole.  The entire
point-dependent frequency list stays measurable and is not replaced by
a fixed list of centers. -/
theorem dyadic_selection_on_mass {ι X:Type*}[MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]
    (B:Set X)(hB:MeasurableSet B)(hBpos:0<μ.real B)
    (S:Finset ι)(a:ι→X→ℝ)(ha:∀i∈S,Measurable (a i))
    {q R:ℝ}(hq:0<q)(hR:0<R)(J N:ℕ)(hJ:0<J)(hN:0<N)
    (hUp:∀z∈B,∀i∈S,a i z<q*2^J)(hCard:S.card<2^N)
    (hSum:∀z∈B,R≤(∑i∈S,a i z)-(S.card:ℝ)*q):
    ∃j<J,∃k<N,∃B'⊆B,MeasurableSet B' ∧
      μ.real B / ((J:ℝ)*N) ≤ μ.real B' ∧
      ∀z∈B', R/J ≤ ∑i∈dyadicMassClass S a q j z,a i z ∧
        2^k ≤ (dyadicMassClass S a q j z).card ∧ (dyadicMassClass S a q j z).card < 2^(k+1) ∧
        R/J ≤ 4*(2:ℝ)^k*(q*2^j) := by
  let F:Finset (ℕ×ℕ):=Finset.range J ×ˢ Finset.range N
  let C:=fun p:ℕ×ℕ=>dyadicGoodSet B S a q R J p.1 p.2
  have hcover:B⊆⋃p∈F,C p:=by
    intro z hz
    obtain ⟨j,hj,hjSum⟩:=dyadicMassClass_large S a hq J hJ z (hUp z hz) (hSum z hz)
    let card:ℕ:=(dyadicMassClass S a q j z).card
    have hc:0<card:=by
      by_contra! h
      have hc':card=0:=by omega
      have hEmpty:dyadicMassClass S a q j z=∅:=Finset.card_eq_zero.mp hc'
      rw [hEmpty,Finset.sum_empty] at hjSum
      exact (not_le_of_gt (div_pos hR (by exact_mod_cast hJ))) hjSum
    have hcN:card<2^N:=(Finset.card_filter_le S _).trans_lt hCard
    obtain ⟨k,hk,hlo,hhi⟩:=dyadic_bin_exists (q:=1) (x:=(card:ℝ)) (by norm_num)
      (by exact_mod_cast hc) N (by simpa using (show (card:ℝ)<(2:ℝ)^N by exact_mod_cast hcN))
    have hlo':2^k≤card:=by exact_mod_cast (show (2:ℝ)^k≤(card:ℝ) by simpa using hlo)
    have hhi':card<2^(k+1):=by exact_mod_cast (show (card:ℝ)<(2:ℝ)^(k+1) by simpa using hhi)
    exact Set.mem_iUnion₂.mpr ⟨(j,k),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hj,Finset.mem_range.mpr hk⟩,hz,hjSum,hlo',hhi'⟩
  have hTall:μ.real B ≤ ∑p∈F,μ.real (C p):=
    (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hF:F.Nonempty:=⟨(0,0),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hJ,Finset.mem_range.mpr hN⟩⟩
  have hFact:0<(J:ℝ)*N:=mul_pos (by exact_mod_cast hJ) (by exact_mod_cast hN)
  have hExists:∃p∈F,μ.real B/((J:ℝ)*N) ≤ μ.real (C p):=by
    by_contra! h
    have hsm:=Finset.sum_lt_sum_of_nonempty (s:=F) (f:=fun p=>μ.real (C p))
      (g:=fun _=>μ.real B/((J:ℝ)*N)) hF h
    simp only [Finset.sum_const,F,Finset.card_product,Finset.card_range,nsmul_eq_mul,Nat.cast_mul] at hsm
    rw [mul_div_cancel₀ _ hFact.ne'] at hsm
    exact (not_lt_of_ge hTall) hsm
  obtain ⟨⟨j,k⟩,hp,hmass⟩:=hExists
  have hmem:=Finset.mem_product.mp hp
  refine ⟨j,Finset.mem_range.mp hmem.1,k,Finset.mem_range.mp hmem.2,C (j,k),inter_subset_left,
    dyadicGoodSet_measurable B hB S a ha q R J j k,hmass,?_⟩
  intro z hz
  change z∈dyadicGoodSet B S a q R J j k at hz
  refine ⟨hz.2.1,hz.2.2.1,hz.2.2.2,?_⟩
  let G:=dyadicMassClass S a q j z
  have hBound:∑i∈G,a i z ≤ (G.card:ℝ)*(q*2^(j+1)):=by
    calc
      _≤∑i∈G,q*2^(j+1):=Finset.sum_le_sum (fun i hi=>((dyadicMassClass_mem S a q j z i).mp hi).2.2.le)
      _=_:=by simp
  have hCd:(G.card:ℝ)≤(2:ℝ)^(k+1):=by exact_mod_cast hz.2.2.2.le
  apply hz.2.1.trans (hBound.trans _)
  calc
    _≤(2:ℝ)^(k+1)*(q*2^(j+1)):=mul_le_mul_of_nonneg_right hCd (by positivity)
    _=_:=by rw [pow_succ,pow_succ];ring

end R532.CFJLZSelection
