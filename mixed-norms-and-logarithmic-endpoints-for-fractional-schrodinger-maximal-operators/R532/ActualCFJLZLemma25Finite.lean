module
public import R532.ActualCFJLZPhysicalIncidence

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

/-- Quantitative finite form of the literal heavy-tube argument.
The sole analytic incidence input is the exact intermediate Lemma2.3
interface; the mass distribution, two dyadic selections, tube budget,
slope separation, both interval counts and unit-square normalization
are genuine proved constructions. -/
theorem actual_CFJLZ_lemma25_finite {α:Type}
    (T:BetaFrequencyTree)(μ:Measure Plane)[IsFiniteMeasure μ]
    (o:Plane){K d β Λ C D Dv:ℝ}(hK:2 ≤ K)(hHK:T.H ≤ K)(hd:0 ≤ d)
    (hβ:0 ≤ β)(hβd:β ≤ min d (2-d))(hΛ:0<Λ)(hC:0<C)(hD:2 ≤ D)(hDv:0<Dv)
    (E:Set Plane)(hE:MeasurableSet E)(hEsub:E⊆halfOpenSquare o (K^2))
    (hGrowth:∀c l,K  ≤  l  →  l  ≤  K^2  →  μ.real (E∩closedSquare c l)  ≤  C*(l/K^2)^d)
    (e:ℕ → Plane → ℝ)(he:∀i∈T.freqKeys,∀z,0 ≤ e i z)(hm:∀i∈T.freqKeys,Measurable (e i))
    (key:α → ℕ)(intercept p:α → ℝ)(hp:∀t,0 ≤ p t)(hpSum:Summable p)
    (v:ℕ → ℝ){c V δ η cInc s R err X q F:ℝ}
    (hc:0<c)(hDc:1/c ≤ Dv)(hδDv:1/T.H ≤ Dv*δ)(hδ:0<δ)(hδD:1/T.H ≤ D*δ)
    (hηβ:η ≤ β)(hInc:CFJLZIncidenceAt d η V δ cInc)
    (hcInc:0<cInc)(hs:0<s)(hR:0 ≤ R)(hF:1 ≤ F)(hRF:R ≤ F*δ*K^2)
    (hsep:∀t u,key t=key u → t≠u → s ≤ |intercept t-intercept u|)
    (hV:∀i∈T.freqKeys,|v i| ≤ V)
    (hVsep:∀i∈T.freqKeys,∀j∈T.freqKeys,c*|T.freq i-T.freq j| ≤ |v i-v j|)
    (hVδ:10*δ ≤ c/T.H)
    (hdom:∀z∈E,∀i∈T.freqKeys,e i z  ≤ 
      (∑t∈tubeCandidateList key intercept hs hsep i (z.1-z.2*v i) R hR,p t)+err)
    (hq:0<q)(herr:err<q)(hX:0<X)
    (J N:ℕ)(hJ:0<J)(hN:0<N)
    (hUpper:(∑'t,p t)+err<q*2^J)(hCard:T.freqKeys.card<2^N)
    (hDiscard:(T.freqKeys.card:ℝ)*q ≤ X/2)
    (hTwo:16*(J:ℝ)*Λ/X*((T.branching:ℝ)*Dv)^β  ≤  δ^(-η^3)):
    let Bad:=E∩{z|X<betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ T.depth 0 z}
    0<μ.real Bad  → 
    ∃j<J,∃k<N,
      let a₁:=q*(2:ℝ)^j
      let u:ℝ:=(2:ℝ)^k
      let A:=2*Λ/a₁*((T.branching:ℝ)*Dv)^β
      X ≤ 8*(J:ℝ)*u*a₁ ∧
      cInc*δ^(2*η-d/2)*(A*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ)*
        (μ.real Bad/((J:ℝ)*N))/(C*D^d)  ≤ 
        F*((2*R/s+1)*(∑'t,p t))/(a₁-err) :=by
  dsimp
  let Bad:=E∩{z|X<betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ T.depth 0 z}
  intro hBadpos
  let a:=betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ
  have hTree:=betaTree_physical_redistribution T e β Λ hΛ.le he hm
  have hMeas:∀i∈T.freqKeys,Measurable (a i):=fun i hi=>(hTree.1 i hi).1
  have hBad:MeasurableSet Bad:=hE.inter (measurableSet_lt measurable_const
    (betaTreeMassWeight_measurable T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ hm _ _).2)
  have hUp:∀z∈Bad,∀i∈T.freqKeys,a i z<q*2^J:=by
    intro z hz i hi
    have h:=hdom z hz.1 i hi
    have H:=hpSum.sum_le_tsum (tubeCandidateList key intercept hs hsep i (z.1-z.2*v i) R hR)
      (fun t _=>hp t)
    exact ((hTree.1 i hi).2 z |>.2).trans_lt (h.trans_lt (by linarith only [H,hUpper]))
  have hSum:∀z∈Bad,X/2  ≤  (∑i∈T.freqKeys,a i z)-(T.freqKeys.card:ℝ)*q:=by
    intro z hz
    rw [hTree.2.1 z]
    have h: X<betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ T.depth 0 z:=hz.2
    linarith only [h,hDiscard]
  obtain ⟨j,hj,k,hk,B,hBsub,hB,hBmass,hData⟩:=
    dyadic_selection_on_mass μ Bad hBad hBadpos T.freqKeys a hMeas hq (by positivity :0<X/2)
      J N hJ hN hUp hCard hSum
  let a₁:=q*(2:ℝ)^j
  let u:ℝ:=(2:ℝ)^k
  let A:=2*Λ/a₁*((T.branching:ℝ)*Dv)^β
  have ha₁:0<a₁:=by positivity
  have hu:0<u:=by positivity
  have hA:0<A:=mul_pos (div_pos (by positivity) ha₁) (Real.rpow_pos_of_pos (mul_pos T.branching_pos hDv) _)
  have hBpos:0<μ.real B:=(div_pos hBadpos (by positivity)).trans_le hBmass
  have hBne:B.Nonempty:=by
    by_contra! h
    rw [h,measureReal_empty] at hBpos
    exact (lt_irrefl _ hBpos)
  obtain ⟨z₀,hz₀⟩:=hBne
  have hUa:X ≤ 8*(J:ℝ)*u*a₁:=by
    have H: X/2/(J:ℝ) ≤ 4*u*a₁:=(hData z₀ hz₀).2.2.2
    rw [div_le_iff₀ (show 0<(J:ℝ) by exact_mod_cast hJ)] at H
    nlinarith only [H]
  have hTwoA:A ≤ u*δ^(-η^3):=by
    have hA1:1/a₁  ≤  (8*(J:ℝ)*u)/X:=by
      apply (div_le_div_iff₀ ha₁ hX).mpr
      linarith only [hUa]
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1 (show 0 ≤ 2*Λ by positivity))
      (Real.rpow_nonneg (mul_nonneg T.branching_pos.le hDv.le) β)
    have hEq:2*Λ*((8*(J:ℝ)*u)/X)*((T.branching:ℝ)*Dv)^β =
        u*(16*(J:ℝ)*Λ/X*((T.branching:ℝ)*Dv)^β):=by ring
    rw [hEq] at hh
    unfold A
    rw [div_eq_mul_one_div]
    exact hh.trans (mul_le_mul_of_nonneg_left hTwo hu.le)
  let L:=dyadicMassClass T.freqKeys a q j
  have hqle:q ≤ a₁:=by
    have hpow:1 ≤ (2:ℝ)^j:=one_le_pow₀ (by norm_num)
    simpa using mul_le_mul_of_nonneg_left hpow hq.le
  obtain ⟨Bank,hBank,hTube⟩:=tube_global_heavy key intercept p hs hsep hp hpSum hR (herr.trans_le hqle)
  have hExist:∀z∈B,∀i∈L z,∃t∈Bank,key t=i ∧ |z.1-z.2*v i-intercept t| ≤ R :=by
    intro z hz i hi
    have hI:= (dyadicMassClass_mem T.freqKeys a q j z i).mp hi
    have H:=hdom z (hBsub hz).1 i hI.1
    exact hTube i (z.1-z.2*v i) (a i z) hI.2.1 (((hTree.1 i hI.1).2 z).2.trans H)
  obtain ⟨L',hL'⟩:=actualLabelList_family key Bank B L
    (fun z i t=>|z.1-z.2*v i-intercept t| ≤ R) hExist
  have hLabels:∀z∈B,L' z⊆Bank ∧ u ≤ (L' z).card:=by
    intro z hz
    refine ⟨(hL' z hz).1,?_⟩
    rw [(hL' z hz).2.1]
    have H:2^k ≤ (L z).card:=(hData z hz).2.1
    unfold u
    exact_mod_cast H
  have hLines:∀z∈B,∀t∈L' z,|v (key t)| ≤ V ∧ |z.1-z.2*v (key t)-intercept t| ≤ F*δ*K^2:=by
    intro z hz t ht
    have H:=(hL' z hz).2.2.2.1 t ht
    exact ⟨hV (key t) ((Finset.mem_filter.mp H.1).1),H.2.trans hRF⟩
  have hSeparation:∀z∈B,∀t∈L' z,∀s'∈L' z,t≠s' → 10*δ ≤ |v (key t)-v (key s')|:=by
    intro z hz t ht s' hs' hne
    have H:=(hL' z hz)
    have hk: key t≠key s':=fun heq=>hne (H.2.2.1 ht hs' heq)
    have h1: key t∈T.freqKeys:=(Finset.mem_filter.mp (H.2.2.2.1 t ht).1).1
    have h2: key s'∈T.freqKeys:=(Finset.mem_filter.mp (H.2.2.2.1 s' hs').1).1
    have hsep':=mul_le_mul_of_nonneg_left (T.freq_sep hk) hc.le
    rw [mul_one_div] at hsep'
    exact hVδ.trans (hsep'.trans (hVsep _ h1 _ h2))
  have hSlope:∀z∈B,∀x y:ℝ,δ ≤ y-x → y-x ≤ 1 → 
      (((L' z).filter (fun t=>v (key t)∈Icc x y)).card:ℝ) ≤ A*(y-x)^β :=by
    intro z hz x y hxy _
    have hEq: ((L' z).filter (fun t=>v (key t)∈Icc x y)).card=((L z).filter (fun i=>v i∈Icc x y)).card:=
      by
        convert (hL' z hz).2.2.2.2 (fun i=>v i∈Icc x y) using 1 <;> congr 1 <;> ext t <;> simp
    rw [hEq]
    have hWindow:=betaFinalMass_slope_count T e β Λ hβ hΛ.le he hm v hc hDv hDc hVsep z (L z)
      (Finset.filter_subset _ _) ha₁ (fun i hi=>(dyadicMassClass_mem T.freqKeys a q j z i).mp hi |>.2.1)
      x (y-x) (hδDv.trans (mul_le_mul_of_nonneg_left hxy hDv.le))
    have hEq:x+(y-x)=y:=by ring
    rw [hEq] at hWindow
    exact hWindow
  have hFin:=actual_physical_incidence μ o hK T.H_pos hHK hD hd hC E B hE hB
    (hBsub.trans inter_subset_left) hEsub hGrowth hInc hδ hδD hβ hβd hηβ hA hu hF hTwoA
    (fun t=>v (key t)) intercept L' Bank hLabels hLines hSeparation hSlope
  refine ⟨j,hj,k,hk,hUa,?_⟩
  change cInc*δ^(2*η-d/2)*(A*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real Bad/((J:ℝ)*N))/(C*D^d) ≤ F*((2*R/s+1)*(∑'t,p t))/(a₁-err)
  have hC0:0<C*D^d:=mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
  have hFactor:0 ≤ cInc*δ^(2*η-d/2)*(A*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ):=by positivity
  calc
    _ ≤ cInc*δ^(2*η-d/2)*(A*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real B)/(C*D^d):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBmass hFactor) hC0.le
    _ ≤ F*(Bank.card:ℝ):=hFin
    _ ≤ F*(((2*R/s+1)*(∑'t,p t))/(a₁-err)):=mul_le_mul_of_nonneg_left hBank (by linarith)
    _=_:=by ring

end R532.CFJLZSelection
