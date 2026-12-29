module
public import R532.ActualCFJLZFixedTubeIndex
public import R532.ActualCFJLZLemma25

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem actual_CFJLZ_lemma25_physical (L:ℕ)(hL:2≤L)
    (d η τ δ₀ ζ ω b C₀ B c V cI δmax:ℝ)
    (hd:0<d)(hd3:d≤3/2)(hη:η≤d/3)(hτ:τ<η^3)
    (hDisc:0<9-2*(d/3)+δ₀-τ)(hGain:2*ω+ζ+2*η+3*τ/2<δ₀)
    (hb:0<b)(hC₀:0<C₀)(hB:0≤B)(hc:0<c)(hV:0≤V)(hω:0≤ω)(hcI:0<cI)(hδmax:0<δmax)
    (hInc:CFJLZIncidenceUniform d η V δmax cI)(N:ℕ)(hN:20≤ω*N)(Cphase:ℕ→ℝ)(hCV:Cphase 1≤V):
    ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree),T.branching=L→K^b≤(L:ℝ)*T.H→T.H≤K→
      ∀(μ:Measure Plane)[IsFiniteMeasure μ](o:Plane)(E:Set Plane)(M:ℝ),
      0<M→MeasurableSet E→E⊆halfOpenSquare o (K^2)→
      (∀x l,K≤l→l≤K^2→μ.real (E∩closedSquare x l)≤(C₀*M*T.H^ζ)*(l/K^2)^d)→
      ∀(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2)≤B^2)
        (φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass Cphase c φ),
      let W:=K^2/T.H
      let e:=if d<3/2 then cfjlzRetainedMass o T h W V ω φ else cfjlzWeightedMass T h W φ N
      let Λ:=T.H^(-2*(d/3)+δ₀)
      μ.real (E∩{z|Λ*T.H^(-τ)<betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e (d/3) Λ T.depth 0 z})<
        M/(Real.log (2*K))^2:=by
  let cδ:=min (c/20) 1
  have hcδ:0<cδ:=lt_min (by positivity) (by norm_num)
  let Dv:=max (1/c) (1/cδ)
  let D:=max 2 (1/cδ)
  let F:=max 1 ((3*(1+V))/cδ)
  let R:=3*(1+V)
  have hDv:0<Dv:=(one_div_pos.mpr hc).trans_le (le_max_left _ _)
  have hDc:1/c≤Dv:=le_max_left _ _
  have hDvδ:1≤Dv*cδ:=(div_le_iff₀ hcδ).mp (le_max_right _ _)
  have hD:2≤D:=le_max_left _ _
  have hDδ:1≤D*cδ:=(div_le_iff₀ hcδ).mp (le_max_right _ _)
  have hF:1≤F:=le_max_left _ _
  have hRF:R≤F*cδ:=(div_le_iff₀ hcδ).mp (le_max_right _ _)
  have hSep:10*cδ≤c:=by unfold cδ;linarith [min_le_left (c/20) (1:ℝ)]
  have hR:0≤R:=by unfold R;positivity
  obtain ⟨K₀,hMain⟩:=actual_CFJLZ_lemma25_of_incidence (α:=FixedTubeIndex) L hL
    (d:=d) (η:=η) (τ:=τ) (δ₀:=δ₀) (ζ:=ζ) (ω:=ω) (b:=b) (C₀:=C₀)
    (P₀:=B^2/4) (Cerr:=B^2) (s₀:=1) (R₀:=R) (c:=c) (V:=V)
    (cδ:=cδ) (cI:=cI) (δmax:=δmax) (D:=D) (Dv:=Dv) (F₀:=F)
    hd hd3 hη hτ hDisc hGain hb hC₀ (by positivity) (sq_nonneg _) (by norm_num) hR hc hω
    hcδ hcI hδmax hD hDv hDc hDvδ hDδ hSep hF hRF hInc
  filter_upwards [eventually_ge_atTop K₀,eventually_ge_atTop (2:ℝ)] with K hK hK2 T hTL hHlb hHK μ _ o E M hM hE hSub hGrowth h hh hLp hEn φ hφ
  dsimp only
  let W:=K^2/T.H
  let e:=if d<3/2 then cfjlzRetainedMass o T h W V ω φ else cfjlzWeightedMass T h W φ N
  have hW:0<W:=by unfold W;positivity [T.H_pos,show 0<K by linarith]
  have hH:1≤T.H:=by rw [←T.scale_zero];exact T.scale_one_le _
  have hν:∀i∈T.freqKeys,|T.freq i|≤2:=by
    intro i hi
    have H:=((T.freq_range_exact _).mp ⟨i,hi,rfl⟩).1
    exact abs_le.mpr ⟨H.1,H.2.le⟩
  have hVrow:∀i∈T.freqKeys,|-deriv φ (T.freq i)|≤V:=fun i hi=>by rw [abs_neg];exact (phase_class_slope_upper hφ (hν i hi)).trans hCV
  have hVSep:∀i∈T.freqKeys,∀j∈T.freqKeys,c*|T.freq i-T.freq j|≤|(-deriv φ (T.freq i))-(-deriv φ (T.freq j))|:=by
    intro i hi j hj
    rw [show -deriv φ (T.freq i)- -deriv φ (T.freq j)= -(deriv φ (T.freq i)-deriv φ (T.freq j)) by ring,abs_neg]
    exact phase_class_slope_lower hφ hc (hν i hi) (hν j hj)
  have he:∀i∈T.freqKeys,∀z,0≤e i z:=by
    intro i hi z
    unfold e
    split_ifs
    · exact cfjlzRetainedMass_nonneg _ _ _ _ _ _ _ _ _
    · exact cfjlzWeightedMass_nonneg T h hW φ N i z
  have hm:∀i∈T.freqKeys,Measurable (e i):=by
    intro i hi
    unfold e
    split_ifs
    · exact cfjlzRetainedMass_measurable o T h hW V ω φ i
    · exact cfjlzWeightedMass_measurable T h W φ N i
  have hBudget:=fixedTubeMass_budget T h hh hLp hW
  have hTot:∑'t,fixedTubeMass T h W t≤B^2/4:=hBudget.2.trans (by linarith)
  have hsep:∀t u:FixedTubeIndex,t.1=u.1→t≠u→1*K^2/T.H≤|fixedTubeIntercept W t-fixedTubeIntercept W u|:=by
    simpa [one_mul,W] using fixedTube_separated hW
  apply hMain K hK T hTL hHlb hHK μ o E M hM hE hSub hGrowth e he hm
    Prod.fst (fixedTubeIntercept W) (fixedTubeMass T h W) (fixedTubeMass_nonneg T h W) hBudget.1 hTot
    (fun i=> -deriv φ (T.freq i)) hVrow hVSep hsep
  intro z hz i hi
  let x:=z.1-z.2*(-deriv φ (T.freq i))
  have hR':0≤R*T.H^ω*K^2/T.H:=by positivity [T.H_pos]
  have hReq:R*T.H^ω*W=R*T.H^ω*K^2/T.H:=by unfold W;ring
  unfold e
  split_ifs with hd'
  · have hRow:=selectionTube_retained_dominance o T h hW hω φ i hi (by simpa using hVrow i hi) z
    have hC:=fixedTube_candidate_enlarge T h hW i x (3*(1+V)*T.H^ω*W) (R*T.H^ω*K^2/T.H)
      (by positivity [T.H_pos]) (by unfold R at hReq ⊢;rw [hReq])
    exact (hRow.trans hC).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg T.H_pos.le _)))
  · have hRow:=cfjlzWeightedMass_dominance T h hh hLp hW φ N i hi z hω hN hH hB hEn
    have hRbig:T.H^ω*W≤R*T.H^ω*K^2/T.H:=by
      rw [←hReq]
      have H:1≤R:=by unfold R;linarith
      nlinarith only [mul_le_mul_of_nonneg_right H (mul_nonneg (Real.rpow_nonneg T.H_pos.le ω) hW.le)]
    have hC:=fixedTube_candidate_enlarge T h hW i x (T.H^ω*W) (R*T.H^ω*K^2/T.H)
      (by positivity [T.H_pos]) hRbig
    exact hRow.trans (add_le_add hC le_rfl)

end R532.CFJLZSelection
