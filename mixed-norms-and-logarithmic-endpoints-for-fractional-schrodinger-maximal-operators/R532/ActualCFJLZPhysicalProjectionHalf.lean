module
public import R532.ActualCFJLZProjectionLogBudget

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def CFJLZIncidenceUniform (d η V δ₀ cInc:ℝ):Prop:=
  ∀δ,0<δ→δ≤δ₀→CFJLZIncidenceAt d η V δ cInc

/-- Actual physical projection half for selected common dyadic pairs:
both source growth conditions and the two exact tree count constraints
are transferred internally. Only the genuine original Lemma 2.3
numerical incidence callback is external. -/
theorem physical_projection_retains_half (L₀ β d κ ζ θ η η' δ₀ c a₀ C₀ Cg Cn Cl p e cInc V F:ℝ)(m:ℕ)
    (hL₀:1≤L₀)(hβ:0≤β)(hβ₁:β≤1)(hβd:β≤min d (2-d))(hd:0≤d)
    (hη:0<η)(hη':0<η')(hηle:η'≤η)(hηa:η'≤a₀*η)
    (hδ:0<δ₀)(hδ1:δ₀≤1)(hc:0<c)(hSep₀:10*δ₀≤88*c/12)
    (hθ:0≤θ)(hθgap:θ<a₀*η'^3)(hC₀:0<C₀)(hCg:0<Cg)(hCn:0<Cn)(hCl:0<Cl)(hp:0≤p)
    (hE:2*η'<2*e)(hcInc:0<cInc)(hF:1≤F)(hFδ:1≤F*δ₀)(hm:1+V≤m)
    (hInc₁:CFJLZIncidenceUniform 1 η' V δ₀ cInc)(hInc₂:CFJLZIncidenceUniform d η' V δ₀ cInc):
    ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree)(hL:T.branching≤L₀)
      (μ:Measure Plane)[IsFiniteMeasure μ](E₀ B:Set Plane)(hE₀:MeasurableSet E₀)(hB:MeasurableSet B)
      (hBE:B⊆E₀)(o:Plane)(hQ:E₀⊆halfOpenSquare o (K^2))(hM:0<μ.real E₀)
      (FNodes:Finset FrequencyNode)(G:Plane→Finset FrequencyNode)(code:FrequencyNode→Plane→ℕ)(n:ℕ)
      (P:Finset (FrequencyNode×ℕ))(hP:P⊆selectedPairRoster FNodes n)
      (hGM:∀I,MeasurableSet {z|I∈G z})(hCode:∀I,Measurable (code I))
      (φ:ℝ→ℝ)(C:ℕ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hC₁:C 1≤V)
      (hν:∀p∈P,|T.plusMidpoint n p|≤2)
      (level:ℕ)(hLevel:level≤T.depth)(hG:∀z∈B,∀I∈G z,T.validNode I∧I.1=level)
      (g:ℕ)(hMod:∀z∈B,∀I∈G z,I.2%25=g)
      (H A S U Dloss R₀:ℝ)(hH:0<H)(hA:A=T.scale level)(hA₀:K^a₀≤A)(hAS:A≤12*S)
      (hS:1≤S)(hSK:S≤K)(hU:0<U)(hLoss:0<Dloss)(hLossLog:Dloss≤Cl*(Real.log K)^p)(hR₀:0≤R₀)
      (N:ℕ)(hN:(N:ℝ)+2≤Cn*Real.log K)
      (hBound:∀z∈E₀,|z.1|≤R₀∧|z.2|≤R₀)
      (hLinear:∀c l,1≤l→μ.real (closedSquare c l)≤l)
      (hDim:∀c l,K≤l→l≤K^2→μ.real (E₀∩closedSquare c l)≤Cg*μ.real E₀*H^ζ*(l/K^2)^d)
      (hCap₁:∀z∈B,∀J,T.validNode J→level≤J.1→
        ((G z).filter (fun I=>T.ancestor I J)).card ≤ C₀*H^κ*(A/T.scale J.1)^β)
      (hCap₂:∀z∈B,∀J,T.validNode J→level≤J.1→
        ((G z).filter (fun I=>T.ancestor I J)).card ≤ (2*U)*K^θ*(1/T.scale J.1)^η)
      (hUp:∀z∈B,(G z).card ≤ 2*U)
      (hTotal:∑i∈P,μ.real (selectedPairSets B G code n i)≤2*U*μ.real E₀)
      (hLower:U*μ.real E₀/Dloss≤∑i∈P,μ.real (selectedPairSets B G code n i)),
      let E:=selectedPairSets B G code n
      let v:=fun i=>deriv φ (T.plusMidpoint n i)
      let B₁:=projectionPhysicalB1 δ₀ K H S U κ e
      let B₂:=projectionPhysicalB2 δ₀ Cg K H S U (μ.real E₀) κ ζ d e
      (∑i∈P,μ.real (E i))/2 ≤
        ∑i∈P,μ.real (projectionRetained (μ.restrict (E i)) (v i) S (2*(K/S)^2) B₁ B₂ N (E i)):=by
  let CLog:=4*Cn*Cl
  have hCL:0<CLog:=by unfold CLog;positivity
  obtain ⟨D,hD,hSlope⟩:=selected_pair_slope_controls L₀ β d κ θ η η' δ₀ c a₀ C₀ CLog (p+1)
    hL₀ hβ hβ₁ hβd hη hη' hηle hηa hδ hδ1 hc hSep₀ hθ hθgap hC₀ hCL
  let CLog':ℝ:=CLog^(5/2:ℝ)*(2*(F*(((2*(m:ℝ)+1)^2*5)*2)))
  have hCL':0≤CLog':=by unfold CLog';positivity
  have hHalf:=projection_retains_half_of_incidence_high_count CLog' ((p+1)*(5/2:ℝ)) d η' e δ₀ cInc D hCL' hη'.le hδ hcInc hD hE
  filter_upwards [hHalf,hSlope,eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (2:ℝ)] with K hHalf hSlope hK hK2 T hL μ _ E₀ B hE₀ hB hBE o hQ hM FNodes G code n P hP hGM hCode φ C hφ hC₁ hν level hLevel hG g hMod H A S U Dloss R₀ hH hA hA₀ hAS hS hSK hU hLoss hLossLog hR₀ N hN hBound hLinear hDim hCap₁ hCap₂ hUp hTotal hLower
  dsimp
  let E:=selectedPairSets B G code n
  let v:=fun i=>deriv φ (T.plusMidpoint n i)
  let R:=2*(K/S)^2
  let B₁:=projectionPhysicalB1 δ₀ K H S U κ e
  let B₂:=projectionPhysicalB2 δ₀ Cg K H S U (μ.real E₀) κ ζ d e
  let D₂:=2*(N+2:ℝ)*Dloss
  have hS0:0<S:=by linarith
  have hK0:0<K:=by linarith
  have hR:1≤R:=by
    have H:1≤K/S:=(le_div_iff₀ hS0).mpr (by simpa using hSK)
    unfold R
    nlinarith
  have hEM:∀i∈P,MeasurableSet (E i):=fun i _=>selectedPairSets_measurable B hB G hGM code hCode n i
  have hSub:∀i∈P,E i⊆E₀:=fun _ _=>inter_subset_left.trans hBE
  have hV:∀i∈P,|v i|≤V:=fun i hi=>(phase_class_slope_upper hφ (hν i hi)).trans hC₁
  have hUp':∀z∈E₀,((P.filter (fun i=>z∈E i)).card:ℝ)≤2*U:=by
    intro z hz
    by_cases h:z∈B
    · have hS:P.filter (fun i=>z∈E i)⊆(selectedPairRoster FNodes n).filter (fun i=>z∈E i):=Finset.filter_subset_filter _ hP
      have hh:((P.filter (fun i=>z∈E i)).card:ℝ)≤((G z).card:ℝ):=by
        exact_mod_cast ((Finset.card_le_card hS).trans (selectedPair_one_depth_count FNodes B G code n z))
      exact hh.trans (hUp z h)
    · have hh:P.filter (fun i=>z∈E i)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact h ((Finset.mem_filter.mp hi).2.1)
      rw [hh]
      simpa using (show 0≤2*U by positivity)
  have hD₂:0<D₂:=by unfold D₂;positivity
  have hLog:=projection_incidence_log_bound hK hCn hCl hp hLoss hF N m hN hLossLog
  have hLog₂:=projection_double_log_bound hK hCn hCl hp hLoss N hN hLossLog
  have hSl:=hSlope T hL FNodes B G code n P hP μ φ C hφ hν level hLevel hG g hMod H A S U D₂ hH hA hA₀ hAS hSK hU hD₂ hLog₂ hCap₁ hCap₂
  have hInc₁':CFJLZIncidenceAt 1 η' V (δ₀/S) cInc:=hInc₁ _ (div_pos hδ hS0) (div_le_self hδ.le hS)
  have hInc₂':CFJLZIncidenceAt d η' V (δ₀/S) cInc:=hInc₂ _ (div_pos hδ hS0) (div_le_self hδ.le hS)
  exact hHalf μ P E hEM v E₀ hE₀ hSub H S R R₀ V U 2 2 Dloss F κ B₁ B₂ N m hH hS hSK hR hR₀ hU
    (by norm_num) (by norm_num) hLoss hF hFδ hM hV hm (fun i z hz=>hBound z (hBE hz.1))
    hTotal hLower hUp' hLog (projectionPhysicalC δ₀ Cg H S (μ.real E₀) ζ d)
    (fun q hq=>physicalProjection_tests_identity hδ hCg hK0 hH hS0 hU hM q
      (fun r hr=>by subst q;exact zero_lt_one.trans_le (projectionTests_properties hR N _ hq).1))
    hInc₁' hInc₂'
    (fun q hq Q P' hP' hP'M y ρ hρ hρ1=>physicalProjection_growth μ E₀ hE₀ o hK2 hH hS hSK hd hCg hδ hQ hLinear hDim N q hq Q P' hP' hP'M y ρ hρ hρ1)
    (fun q hq z hz=> (hSl (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z).1)
    (fun q hq z hz=> (hSl (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z).2.1 _ (by cases q <;> simp))
    (fun q hq z hz=> (hSl (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z).2.2)

end R532.CFJLZSelection
