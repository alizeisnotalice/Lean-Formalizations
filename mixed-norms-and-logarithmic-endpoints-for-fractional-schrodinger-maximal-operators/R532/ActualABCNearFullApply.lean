module
public import R532.ActualABCRadialSlopes
public import R532.ActualOSWNearFull

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000

/-- Actual finite signed product law receives the near-full physical
thin-tube self-improvement. The only remaining theorem dependency in
this module is the actual OSW weak conclusion, at every exponent in
the exact compact interval. -/
theorem abc_nearFull_finite_of_pointwise {s t σ:ℝ}
    (hs:0<s)(hs1:s≤1)(ht:0<t)(ht1:t≤1)
    (hmin:min s t<σ)(hσ1:σ<1)(hσst:σ<s+t)(hst:s+t<2)
    (hPoint:∀v∈Icc (min s t) σ,OSWWeakConclusion v (s+t)):
    ∃p C:ℝ,1≤p ∧ 0<C ∧ ∀{d A B L ε:ℝ},0<d→d≤1→1≤A→1≤B→2≤L→0<ε→
      16*(A*4^s)*(B*4^t)≤L→ 1/ε≤L→(8:ℝ)/3≤L→ C*ε≤1/4→
      ∀X Y:Finset ℤ,X.Nonempty→Y.Nonempty→
      (∀x∈X,d*(x:ℝ)∈Icc (0:ℝ) 1)→
      (∀y∈Y,d*(y:ℝ)∈Icc (1:ℝ) 2)→
      abcSlopeNC d s A X (fun x:ℤ=>d*(x:ℝ))→abcSlopeNC d t B Y (fun y:ℤ=>d*(y:ℝ))→
      ∃S⊆(Y×ˢY)×ˢ(X×ˢX),
        ((((Y×ˢY)×ˢ(X×ˢX))\S).card:ℝ)≤2*C*ε*(((Y×ˢY)×ˢ(X×ˢX)).card:ℝ) ∧
        abcSlopeNC d σ (8*L^p) S (abcQuadSlope d):=by
  obtain ⟨p,C,hp,hC,hNear⟩:=osw_nearFull_of_pointwise (lt_min hs ht) hmin hσ1 hσst hst hPoint
  refine ⟨p,C,hp,hC,?_⟩
  intro d A B L ε hd hd1 hA hB hL hε hBound hεL hsepL hCε X Y hX hY hXb hYb hf hg
  let μ:=abcPosLaw d X Y
  let ν:=abcNegLaw d X Y
  letI : IsProbabilityMeasure μ:=abcPosLaw_probability hd X Y hX hY
  letI : IsProbabilityMeasure ν:=abcNegLaw_probability hd X Y hX hY
  let G:=abcPosRect×ˢabcNegRect
  let K0:=8*(A*4^s)*(B*4^t)
  let C0:=16*(A*4^s)*(B*4^t)
  obtain ⟨hfP,hfN,htN,htP⟩:=abcLaws_initial hd hs.le hs1 ht.le ht1 hA hB X Y hX hY hf hg
  have hG:MeasurableSet G:=(abcRect_measurable _ _ _ _).prod (abcRect_measurable _ _ _ _)
  have hGsub:G⊆oswBox×ˢoswBox:=fun q hq=>⟨abcPosRect_box hq.1,abcNegRect_box hq.2⟩
  have hSep:∀x y,(x,y)∈G→(3:ℝ)/8 ≤ max |y.re-x.re| |y.im-x.im|:=by
    intro x y hxy
    have hD:(3:ℝ)/8≤x.im-y.im:=by linarith [hxy.1.2.1,hxy.2.2.2]
    rw [abs_sub_comm y.im x.im]
    exact hD.trans ((le_abs_self _).trans (le_max_right _ _))
  have hRev:Prod.swap ⁻¹' G=abcNegRect×ˢabcPosRect:=by ext q;change (q.2∈abcPosRect ∧ q.1∈abcNegRect) ↔ (q.1∈abcNegRect ∧ q.2∈abcPosRect);tauto
  have hMass:(μ.prod ν).real G=1:=abcLaws_relation_full hd hd1 X Y hX hY hXb hYb
  have hK0:0<K0:=by dsimp[K0];positivity
  have hC0:0<C0:=by dsimp[C0];positivity
  have hK0L:K0≤L:=by dsimp[K0,C0] at *;nlinarith only [hBound,show 0≤(A*4^s)*(B*4^t) by positivity]
  have hRevThin:oswPhysicalThin μ (Prod.swap ⁻¹' G) K0 (min s t):=by rw[hRev];exact htP
  obtain ⟨F,hF,hFS,hFM,hThin,_⟩:=hNear L hL μ ν G hG hGsub K0 C0 (3/8) ε hK0 hC0 (by norm_num) hε
    hK0L hBound (by norm_num;exact hsepL) hεL hSep htN hRevThin hfP hfN (by rw[hMass];linarith)
  have hLp:1≤L^p:=Real.one_le_rpow (by linarith) (by linarith)
  obtain ⟨S,hS,hSbad,hSnc⟩:=abc_radial_to_discrete_slopes hd hLp (by linarith [lt_min hs ht]) hσ1.le hCε
    X Y hX hY hXb hYb F hF hFS hFM hThin
  refine ⟨S,hS,?_ ,hSnc⟩
  have he:2*C*ε=2*(C*ε):=by ring
  rwa [he]

end
end R532.OS29
