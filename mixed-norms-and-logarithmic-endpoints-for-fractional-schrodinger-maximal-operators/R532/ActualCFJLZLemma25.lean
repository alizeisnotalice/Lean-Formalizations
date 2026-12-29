module
public import R532.ActualCFJLZLemma25Eventual

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory Asymptotics
open scoped Classical BigOperators ENNReal NNReal

/-- Literal CFJLZ Lemma 2.5, with quantitative exceptional mass
M/log²(2K). All geometric, measurable and numerical inputs have been
derived above. Only the separately developing Wang--Wu estimate
remains as the explicit, exact Lemma2.3 numerical callback.
No final broad-decoupling theorem is asserted here. -/
theorem actual_CFJLZ_lemma25_of_incidence {α:Type}
    (L:ℕ)(hL:2 ≤ L)
    {d η τ δ₀ ζ ω b C₀ P₀ Cerr s₀ R₀ c V cδ cI δmax D Dv F₀:ℝ}
    (hd:0<d)(hd3:d ≤ 3/2)(hη:η ≤ d/3)(hτ:τ<η^3)
    (hDisc:0<9-2*(d/3)+δ₀-τ)
    (hGain:2*ω+ζ+2*η+3*τ/2<δ₀)
    (hb:0<b)(hC₀:0<C₀)(hP₀:0 ≤ P₀)(hCerr:0 ≤ Cerr)
    (hs₀:0<s₀)(hR₀:0 ≤ R₀)(hc:0<c)(hω:0 ≤ ω)
    (hcδ:0<cδ)(hcI:0<cI)(hδmax:0<δmax)
    (hD:2 ≤ D)(hDv:0<Dv)(hDc:1/c ≤ Dv)(hδDv:1 ≤ Dv*cδ)(hδD:1 ≤ D*cδ)
    (hFc:10*cδ ≤ c)(hF₀:1 ≤ F₀)(hR_F:R₀ ≤ F₀*cδ)
    (hInc:∀δ,0<δ → δ ≤ δmax → CFJLZIncidenceAt d η V δ cI):
    ∃K₀:ℝ,∀K≥K₀,∀(T:BetaFrequencyTree),T.branching=L → 
      K^b ≤ (L:ℝ)*T.H → ∀(hHK:T.H ≤ K),
      ∀(μ:Measure Plane)[IsFiniteMeasure μ] (o:Plane)(E:Set Plane)(M:ℝ),
      0<M → MeasurableSet E → E⊆halfOpenSquare o (K^2) → 
      (∀c l,K ≤ l → l ≤ K^2 → μ.real (E∩closedSquare c l) ≤ (C₀*M*T.H^ζ)*(l/K^2)^d) → 
      ∀(e:ℕ → Plane → ℝ), (∀i∈T.freqKeys,∀z,0 ≤ e i z) → 
      (∀i∈T.freqKeys,Measurable (e i)) → 
      ∀(key:α → ℕ)(intercept p:α → ℝ),(∀t,0 ≤ p t) → Summable p → (∑'t,p t) ≤ P₀ → 
      ∀(v:ℕ → ℝ),(∀i∈T.freqKeys,|v i| ≤ V) → 
      (∀i∈T.freqKeys,∀j∈T.freqKeys,c*|T.freq i-T.freq j| ≤ |v i-v j|) → 
      ∀(hsep:∀t u,key t=key u → t≠u → s₀*K^2/T.H ≤ |intercept t-intercept u|),
      (∀z∈E,∀i∈T.freqKeys,e i z ≤ 
        (∑t∈tubeCandidateList key intercept (div_pos (mul_pos hs₀ (sq_pos_of_pos (T.H_pos.trans_le hHK))) T.H_pos) hsep i (z.1-z.2*v i)
          (R₀*T.H^ω*K^2/T.H) (by positivity [T.H_pos]),p t)+Cerr*T.H^(-20:ℝ)) → 
      let Λ:=T.H^(-2*(d/3)+δ₀)
      μ.real (E∩{z|Λ*T.H^(-τ)<betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e (d/3) Λ T.depth 0 z}) <
        M/(Real.log (2*K))^2 :=by
  let β:=d/3
  have hβ:0 ≤ β:=by positivity
  have hβd:β ≤ min d (2-d):=le_min (by unfold β;linarith) (by unfold β;linarith)
  let Cfinal:=2*(F₀*(2*R₀/s₀+1)*P₀)*C₀*D^d/
        (cI*cδ^(2*η-2*β)*(2*((L:ℝ)*Dv)^β)^(-1/2:ℝ))
  have hCfinal:0 ≤ Cfinal:=by positivity [show 0<D by linarith,show 0<(L:ℝ) by exact_mod_cast (show 0<L by omega)]
  have hLr:2 ≤ (L:ℝ):=by exact_mod_cast hL
  have hNum:=heavy_eventual_numeric P₀ Cerr (L:ℝ) Dv cδ b β η τ δ₀ ζ ω Cfinal
    hP₀ hCerr hLr hDv hcδ hb hCfinal hτ hDisc hGain
  obtain ⟨H₀,hH₀⟩:=eventually_atTop.1 hNum
  let H₁:=max (max H₀ 1) (cδ/δmax)
  have hH₁:0<H₁:=(by norm_num : (0:ℝ)<1).trans_le ((le_max_right H₀ 1).trans (le_max_left _ _))
  let K₀:=max 2 (((L:ℝ)*H₁)^(1/b))
  refine ⟨K₀,?_⟩
  intro K hK T hTL hComp hHK μ inst o E M hM hE hEsub hGrowth e he hm key intercept p hp hpSum hP v hV hVsep hsep hdom
  have hK2:2 ≤ K:=(le_max_left _ _).trans hK
  have hK0:0<K:=by linarith
  have hL0:0<(L:ℝ):=by linarith
  have hH:=T.H_pos
  have hBase:((L:ℝ)*H₁)^(1/b) ≤ K:=(le_max_right _ _).trans hK
  have hPow:=Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hL0.le hH₁.le) _) hBase hb.le
  rw [←Real.rpow_mul (mul_nonneg hL0.le hH₁.le),show (1/b)*b=1 by field_simp,Real.rpow_one] at hPow
  have hH1:H₁ ≤ T.H:=le_of_mul_le_mul_left (hPow.trans hComp) hL0
  have hH0:H₀ ≤ T.H:=(le_max_left _ _).trans ((le_max_left _ _).trans hH1)
  have hδ: cδ/T.H ≤ δmax:=(div_le_iff₀ hH).mpr (by
    have H: cδ/δmax ≤ T.H:=(le_max_right _ _).trans hH1
    rw [div_le_iff₀ hδmax] at H
    linarith only [H,show T.H*δmax=δmax*T.H by ring])
  obtain ⟨hLarge,hErr,hDiscard,J,N,hJ,hN,hUpper,hCard,hTwo,hFinal⟩:=hH₀ T.H hH0
  have hCardEq:((T.freqKeys.card:ℕ):ℝ)=4*T.H:=by
    simp [BetaFrequencyTree.freqKeys,T.Hnat_cast]
  have hErr1:Cerr*T.H^(-20:ℝ) ≤ 1:=by
    have hHon:1 ≤ T.H:=by rw [←T.scale_zero];exact T.scale_one_le 0
    have hq:T.H^(-10:ℝ) ≤ 1:=by
      rw [←Real.rpow_zero T.H]
      exact Real.rpow_le_rpow_of_exponent_le hHon (by norm_num)
    linarith only [hErr,hq]
  have hCard':T.freqKeys.card<2^N:=by
    have H:(T.freqKeys.card:ℝ)<(2:ℝ)^N:=by rw [hCardEq];exact hCard
    exact_mod_cast H
  have hDiscard':(T.freqKeys.card:ℝ)*T.H^(-10:ℝ) ≤ T.H^(-2*β+δ₀)*T.H^(-τ)/2:=by
    rw [hCardEq];exact hDiscard
  have hTwo':16*(J:ℝ)*T.H^τ*((T.branching:ℝ)*Dv)^β ≤ (cδ/T.H)^(-η^3):=by
    rw [hTL]
    exact hTwo
  have hBudget:=actual_CFJLZ_lemma25_budget T μ o hK2 hHK hd.le hβ hβd
    (show d=3*β by unfold β;ring) hD hDv hM hC₀ hP₀ hcδ hcI hη hω hs₀ hR₀ hF₀ hR_F
    hc hFc hDc hδDv hδD E hE hEsub hGrowth e he hm key intercept p hp hpSum hP v hV hVsep
    (hInc _ (div_pos hcδ hH) hδ) hErr hsep hdom J N hJ hN
    (lt_of_le_of_lt (add_le_add le_rfl hErr1) hUpper) hCard' hDiscard' hTwo'
  dsimp at hBudget
  rw [hTL] at hBudget
  have hFinalK:=hFinal K hK2 hComp
  apply hBudget.trans_lt
  calc
    _=M*(Cfinal*((J:ℝ)*N)*(8*(J:ℝ))^(3/2:ℝ)*T.H^(2*ω+ζ+2*η+3*τ/2-δ₀)):=by unfold Cfinal;ring
    _<M*(1/(Real.log (2*K))^2):=mul_lt_mul_of_pos_left hFinalK hM
    _=_:=by ring

end R532.CFJLZSelection
