module
public import R532.ActualCFJLZLemma25Powers

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

/-- Exact exponent of the exceptional mass, with every power loss and
the actual two dyadic class counts retained. The sole pending theorem
input is the literal (2.8) incidence estimate. -/
theorem actual_CFJLZ_lemma25_budget {α:Type}
    (T:BetaFrequencyTree)(μ:Measure Plane)[IsFiniteMeasure μ](o:Plane)
    {K d β D Dv M C₀ P₀ cδ cI η τ δ₀ ζ ω s₀ R₀ F₀ c V:ℝ}
    (hK:2 ≤ K)(hHK:T.H ≤ K)(hd:0 ≤ d)(hβ:0 ≤ β)(hβd:β ≤ min d (2-d))(hβEq:d=3*β)
    (hD:2 ≤ D)(hDv:0<Dv)(hM:0<M)(hC₀:0<C₀)(hP₀:0 ≤ P₀)(hcδ:0<cδ)(hcI:0<cI)
    (hηβ:η ≤ β)(hω:0 ≤ ω)(hs₀:0<s₀)(hR₀:0 ≤ R₀)(hF₀:1 ≤ F₀)(hR_F:R₀ ≤ F₀*cδ)
    (hc:0<c)(hFc:10*cδ ≤ c)(hDc:1/c ≤ Dv)(hδDv:1 ≤ Dv*cδ)(hδD:1 ≤ D*cδ)
    (E:Set Plane)(hE:MeasurableSet E)(hEsub:E⊆halfOpenSquare o (K^2))
    (hGrowth:∀c l,K  ≤  l  →  l  ≤  K^2  →  μ.real (E∩closedSquare c l) ≤ (C₀*M*T.H^ζ)*(l/K^2)^d)
    (e:ℕ → Plane → ℝ)(he:∀i∈T.freqKeys,∀z,0 ≤ e i z)(hm:∀i∈T.freqKeys,Measurable (e i))
    (key:α → ℕ)(intercept p:α → ℝ)(hp:∀t,0 ≤ p t)(hpSum:Summable p)(hP:(∑'t,p t) ≤ P₀)
    (v:ℕ → ℝ)(hV:∀i∈T.freqKeys,|v i| ≤ V)
    (hVsep:∀i∈T.freqKeys,∀j∈T.freqKeys,c*|T.freq i-T.freq j| ≤ |v i-v j|)
    (hInc:CFJLZIncidenceAt d η V (cδ/T.H) cI)
    {err:ℝ}(herr:err ≤ T.H^(-10:ℝ)/2)
    (hsep:∀t u,key t=key u → t≠u → s₀*K^2/T.H ≤ |intercept t-intercept u|)
    (hdom:∀z∈E,∀i∈T.freqKeys,e i z  ≤ 
      (∑t∈tubeCandidateList key intercept (show 0<s₀*K^2/T.H by positivity [T.H_pos]) hsep
        i (z.1-z.2*v i) (R₀*T.H^ω*K^2/T.H) (by positivity [T.H_pos]),p t)+err)
    (J N:ℕ)(hJ:0<J)(hN:0<N)
    (hUpper:P₀+err<T.H^(-10:ℝ)*2^J)(hCard:T.freqKeys.card<2^N)
    (hDiscard:(T.freqKeys.card:ℝ)*T.H^(-10:ℝ) ≤ (T.H^(-2*β+δ₀)*T.H^(-τ))/2)
    (hTwo:16*(J:ℝ)*T.H^τ*((T.branching:ℝ)*Dv)^β  ≤  (cδ/T.H)^(-η^3)):
    let Λ:=T.H^(-2*β+δ₀)
    let X:=Λ*T.H^(-τ)
    let Bad:=E∩{z|X<betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ T.depth 0 z}
    μ.real Bad  ≤ 
      (2*(F₀*(2*R₀/s₀+1)*P₀)*C₀*D^d/
        (cI*cδ^(2*η-2*β)*(2*((T.branching:ℝ)*Dv)^β)^(-1/2:ℝ)))*
      M*((J:ℝ)*N)*(8*(J:ℝ))^(3/2:ℝ)*T.H^(2*ω+ζ+2*η+3*τ/2-δ₀) :=by
  dsimp
  let H:=T.H
  have hH:0<H:=T.H_pos
  have hHone:1 ≤ H:=by
    change 1≤T.H
    rw [←T.scale_zero]
    exact T.scale_one_le 0
  let Λ:=H^(-2*β+δ₀)
  let X:=Λ*H^(-τ)
  let q:=H^(-10:ℝ)
  let F:=F₀*H^ω
  let s:=s₀*K^2/H
  let R:=R₀*H^ω*K^2/H
  let δ:=cδ/H
  let Q₀:=F₀*(2*R₀/s₀+1)*P₀
  let Bad:=E∩{z|X<betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ T.depth 0 z}
  have hΛ:0<Λ:=Real.rpow_pos_of_pos hH _
  have hX:0<X:=mul_pos hΛ (Real.rpow_pos_of_pos hH _)
  have hq:0<q:=Real.rpow_pos_of_pos hH _
  have hs:0<s:=by positivity
  have hR:0 ≤ R:=by positivity
  have hδ:0<δ:=div_pos hcδ hH
  have hpow:1 ≤ H^ω:=Real.one_le_rpow hHone hω
  have hF:1 ≤ F:=by
    exact (by nlinarith only [mul_le_mul_of_nonneg_right hF₀ (show 0 ≤ H^ω by positivity),hpow] :1 ≤ F)
  have hRF:R ≤ F*δ*K^2:=by
    unfold R F δ
    have H1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR_F (Real.rpow_nonneg hH.le ω)) (sq_nonneg K)
    have H2:=div_le_div_of_nonneg_right H1 hH.le
    convert H2 using 1 <;> ring
  have hδDv':1/H ≤ Dv*δ:=by
    unfold δ
    rw [div_le_iff₀ hH]
    field_simp [hH.ne']
    exact hδDv
  have hδD':1/H ≤ D*δ:=by
    unfold δ
    rw [div_le_iff₀ hH]
    field_simp [hH.ne']
    exact hδD
  have hcD:10*δ ≤ c/H:=by
    unfold δ
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hFc hH.le
  have hTwo':16*(J:ℝ)*Λ/X*((T.branching:ℝ)*Dv)^β ≤ δ^(-η^3):=by
    have hRatio:Λ/X=H^τ:=by
      unfold X
      rw [Real.rpow_neg hH.le]
      field_simp [hΛ.ne',(Real.rpow_pos_of_pos hH τ).ne']
    calc
      _=16*(J:ℝ)*(Λ/X)*((T.branching:ℝ)*Dv)^β:=by ring
      _=16*(J:ℝ)*H^τ*((T.branching:ℝ)*Dv)^β:=by rw [hRatio]
      _≤_:=hTwo
  have hC:0<C₀*M*H^ζ:=mul_pos (mul_pos hC₀ hM) (Real.rpow_pos_of_pos hH _)
  by_cases hY:0<μ.real Bad
  · obtain ⟨j,hj,k,hk,hUa,hFin⟩:=actual_CFJLZ_lemma25_finite T μ o hK hHK hd hβ hβd hΛ hC hD hDv E hE hEsub hGrowth e he hm
      key intercept p hp hpSum v hc hDc hδDv' hδ hδD' hηβ hInc hcI hs hR hF hRF hsep hV hVsep hcD hdom hq
      (lt_of_le_of_lt herr (by linarith)) hX J N hJ hN
      (lt_of_le_of_lt (add_le_add hP le_rfl) hUpper) hCard hDiscard hTwo' hY
    let a₁:=q*(2:ℝ)^j
    let u:ℝ:=(2:ℝ)^k
    let T₀:=2*Λ*((T.branching:ℝ)*Dv)^β
    have ha₁:0<a₁:=by positivity
    have hu:0<u:=by positivity
    have hT₀:0<T₀:=mul_pos (by positivity) (Real.rpow_pos_of_pos (mul_pos T.branching_pos hDv) _)
    have hErr:err ≤ a₁/2:=by
      have hpow:1 ≤ (2:ℝ)^j:=one_le_pow₀ (by norm_num)
      have hh:q ≤ a₁:=by simpa [a₁] using mul_le_mul_of_nonneg_left hpow hq.le
      exact herr.trans (by linarith only [hh])
    have hQ: F*(2*R/s+1)*(∑'t,p t)  ≤  Q₀*H^(2*ω):=by
      have hRatio:R/s=(R₀/s₀)*H^ω:=by
        unfold R s
        field_simp [hs₀.ne',show K≠0 by linarith,hH.ne']
      have hT:2*R/s+1 ≤ (2*R₀/s₀+1)*H^ω:=by
        rw [mul_div_assoc,hRatio]
        calc
          _≤2*((R₀/s₀)*H^ω)+H^ω:=add_le_add le_rfl hpow
          _=_:=by ring
      have hNo:0 ≤ F:=by linarith
      have hSum:0 ≤ ∑'t,p t:=tsum_nonneg hp
      have hb:(F*(2*R/s+1))*(∑'t,p t)  ≤  (F*((2*R₀/s₀+1)*H^ω))*P₀:=
        mul_le_mul (mul_le_mul_of_nonneg_left hT hNo) hP hSum (by positivity)
      apply hb.trans_eq
      unfold F Q₀
      rw [show 2*ω=ω+ω by ring,Real.rpow_add hH]
      ring
    have hFin':cI*δ^(2*η-d/2)*((T₀/a₁)*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ)*
        (μ.real Bad/((J:ℝ)*N))/(C₀*M*H^ζ*D^d)  ≤  (Q₀*H^(2*ω))/(a₁-err):=by
      have heq:T₀/a₁=2*Λ/a₁*((T.branching:ℝ)*Dv)^β:=by unfold T₀;ring
      rw [heq]
      apply hFin.trans
      have hAE:0 ≤ a₁-err:=by linarith only [ha₁,hErr]
      change F*((2*R/s+1)*(∑'t,p t))/(a₁-err) ≤ _
      rw [←mul_assoc]
      exact div_le_div_of_nonneg_right hQ hAE
    have hb:=heavy_bad_mass_bound hcI hδ hT₀ ha₁ hu hX (show 0<(J:ℝ) by exact_mod_cast hJ)
      (show 0<(N:ℝ) by exact_mod_cast hN) (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _))
      hY.le (by positivity) hErr hUa hFin'
    exact lemma25_power_bound hH T.branching_pos hDv (by linarith) hcδ hcI
      (by exact_mod_cast hJ) (by exact_mod_cast hN) hC₀ hM (by positivity) hY.le hβEq hb
  · have hEq:μ.real Bad=0:=le_antisymm (not_lt.mp hY) measureReal_nonneg
    change μ.real Bad ≤ _
    rw [hEq]
    positivity [T.branching_pos,hH,show 0<D by linarith]

end R532.CFJLZSelection
