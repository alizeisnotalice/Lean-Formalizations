module
public import R532.ActualCFJLZPhysicalEnergyContradiction

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Concrete common length package. Each field is an actual Borel set,
frequency interval, original point-dependent group, or estimate on
those exact objects. No new measure or phase is chosen. -/
structure CFJLZBadSelection
    (K H lam β τ θ η v γ e C₀ C₁ Cd Cl Ca Cn a₀ pLog qLog:ℝ)
    (T:BetaFrequencyTree)(μ:Measure Plane)(E₀:Set Plane)
    (φ:ℝ→ℝ)(h:ℝ→ℂ) where
  B:Set Plane
  B_meas:MeasurableSet B
  B_sub:B⊆E₀
  F:Finset FrequencyNode
  g:GroupIndex
  F_group:∀I∈F,I.1=g.1∧I.2%25=g.2.2
  g_depth:g.1≤T.depth
  G:Plane→Finset FrequencyNode
  G_meas:∀I,MeasurableSet {z|I∈G z}
  G_sub:∀z∈B,G z⊆F
  G_valid:∀z∈B,∀I∈G z,T.validNode I∧I.1=g.1
  G_mod:∀z∈B,∀I∈G z,I.2%25=g.2.2
  code:FrequencyNode→Plane→ℕ
  code_meas:∀I,Measurable (code I)
  n:ℕ
  pairs:Finset (FrequencyNode×ℕ)
  pairs_sub:pairs⊆selectedPairRoster F n
  A:ℝ
  A_eq:A=T.scale g.1
  A_large:K^a₀≤A
  S:ℝ
  S_eq:S=min (1/(12/(T.scale g.1*(2:ℝ)^n))) K
  S_lower:8≤S
  S_upper:S≤K
  A_S:A≤12*S
  U:ℝ
  U_pos:0<U
  U_count:U≤C₁*H^(-τ/2)*A^β
  a₁:ℝ
  a₁_lower:K^(-20:ℝ)≤a₁
  ν_bound:∀i∈pairs,|T.plusMidpoint n i|≤2
  N:ℕ
  N_log:(N:ℝ)+2≤Cn*Real.log K
  N_top:2*(K/S)^2≤(2:ℝ)^N
  Dloss:ℝ
  Dloss_pos:0<Dloss
  Dloss_log:Dloss≤Cl*(Real.log K)^pLog
  Lamp:ℝ
  Lamp_nonneg:0≤Lamp
  Lamp_log:Lamp≤Ca*(Real.log K)^qLog
  amp:lam≤Lamp*K^v*U*a₁
  cap1:∀z∈B,∀J,T.validNode J→g.1≤J.1→
    ((G z).filter (fun I=>T.ancestor I J)).card≤C₀*H^(τ/100)*(A/T.scale J.1)^β
  cap2:∀z∈B,∀J,T.validNode J→g.1≤J.1→
    ((G z).filter (fun I=>T.ancestor I J)).card≤(2*U)*K^θ*(1/T.scale J.1)^η
  count_upper:∀z∈B,(G z).card≤2*U
  mass_upper:∑i∈pairs,μ.real (selectedPairSets B G code n i)≤2*U*μ.real E₀
  mass_lower:U*μ.real E₀/Dloss≤∑i∈pairs,μ.real (selectedPairSets B G code n i)
  P_low:∀i∈pairs,∀z∈selectedPairSets B G code n i,
    a₁*K^(-e)≤physicalIntervalAmplitude φ h z (T.plusCellLo i.1 n i.2) (T.plusCellHi i.1 n i.2)
  P_max:∀i∈pairs,∀z∈selectedPairSets B G code n i,∀p' q',
    T.plusCellLo i.1 n i.2≤p'→p'≤q'→q'≤T.plusCellHi i.1 n i.2→
      physicalIntervalAmplitude φ h z p' q'≤Cd*(q'-p')^(4*γ)*
        physicalIntervalAmplitude φ h z (T.plusCellLo i.1 n i.2) (T.plusCellHi i.1 n i.2)/
          (T.plusCellHi i.1 n i.2-T.plusCellLo i.1 n i.2)^(4*γ)

/-- Full actual contradiction for the physical selected common length
package. This combines all the original analytic and projection steps
(2.18)--(2.21). The remaining producer is only the literal (2.17)
group/cardinality selection from failure of (2.16). -/
theorem CFJLZ_bad_selection_impossible (a D γ b e Cd Cb:ℝ)
    (ha:1<a)(hD:0≤D)(hγ:0<γ)(hγ':γ<79)(hb:0<b)(he:0<e)(he1:e≤1)(hCd:0≤Cd)(hCb:0≤Cb)
    (Cphase Ctest:ℕ→ℝ)(c:ℝ)(hCphase:∀j,0≤Cphase j)(hCtest:∀j,0≤Ctest j)
    (hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)
    (hBroad:ActualBroadBound a D γ b Cb Cphase Ctest c)
    (L₀ β d τ θ η η' δ₀ a₀ C₀ C₁ Cg Cn Cl Ca pLog qLog v b₀ c₀ L cInc V F:ℝ)(m:ℕ)
    (hL₀:1≤L₀)(hβ:0≤β)(hβ₁:β≤1)(hβd:β≤min d (2-d))(hd:d=3*β)
    (hη:0<η)(hη':0<η')(hηle:η'≤η)(hηa:η'≤a₀*η)
    (hδ:0<δ₀)(hδ1:δ₀≤1)(hc:0<c)(hSep₀:10*δ₀≤88*c/12)
    (hθ:0≤θ)(hθgap:θ<a₀*η'^3)(hC₀':0<C₀)(hC₁':0<C₁)(hCg:0<Cg)(hCn:0<Cn)(hCl:0<Cl)(hCa:0≤Ca)
    (hp:0≤pLog)(hq:0≤qLog)(hE:2*η'<2*e)(hcInc:0<cInc)(hF:1≤F)(hFδ:1≤F*δ₀)(hm:1+V≤m)(hCV:Cphase 1≤V)
    (hInc₁:CFJLZIncidenceUniform 1 η' V δ₀ cInc)(hInc₂:CFJLZIncidenceUniform d η' V δ₀ cInc)
    (hτ:0<τ)(hb₀:0<b₀)(hL:0<L)(hev:5*e+2*v≤6*e)(hGap:6*e+2*c₀<29*b₀*τ/120):
    ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree)(hBranch:T.branching≤L₀)
      (μ:Measure Plane)[IsFiniteMeasure μ](E₀:Set Plane)(hE₀:MeasurableSet E₀)
      (o:Plane)(hQ:E₀⊆halfOpenSquare o (K^2))(hM:0<μ.real E₀)
      (R₀ H lam:ℝ)(hR₀:0≤R₀)(hH:0<H)(hHlb:K^b₀/L≤H)(hlam:0≤lam)
      (hBound:∀z∈E₀,|z.1|≤R₀∧|z.2|≤R₀)(hTime:∀z∈E₀,|z.2|≤K^2)
      (hLinear:∀c l,1≤l→μ.real (closedSquare c l)≤l)
      (hDim:∀c l,K≤l→l≤K^2→μ.real (E₀∩closedSquare c l)≤Cg*μ.real E₀*H^(τ/100)*(l/K^2)^d)
      (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)
      (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2)≤1)
      (hLarge:K^(D-2*c₀)<lam^2*(μ.real E₀)^(2/3:ℝ)),
      ¬Nonempty (CFJLZBadSelection K H lam β τ θ η v γ e C₀ C₁ Cd Cl Ca Cn a₀ pLog qLog T μ E₀ φ h):=by
  have hHalf:=physical_projection_retains_half L₀ β d (τ/100) (τ/100) θ η η' δ₀ c a₀ C₀ Cg Cn Cl pLog e cInc V F m
    hL₀ hβ hβ₁ hβd (by rw [hd];positivity) hη hη' hηle hηa hδ hδ1 hc hSep₀ hθ hθgap hC₀' hCg hCn hCl hp hE hcInc hF hFδ hm hInc₁ hInc₂
  obtain ⟨C,hC,hEnergy⟩:=actual_selected_pairs_energy_sum a D γ b e Cd Cb ha hD hγ hγ' hb he he1 hCd hCb Cphase Ctest c hCphase hCtest hC₀ hC₁ hBroad
  have hScalar:=physical_projection_energy_scalar C C₁ Cl Ca pLog qLog β d D e v τ b₀ c₀ L δ₀ Cg
    hC hC₁' hCl hCa hp hq hβ hd hD hτ hb₀ hL hδ hCg hev hGap
  filter_upwards [hHalf,hEnergy,hScalar,eventually_ge_atTop (2:ℝ)] with K hHalf hEnergy hScalar hK T hBranch μ _ E₀ hE₀ o hQ hM R₀ H lam hR₀ hH hHlb hlam hBound hTime hLinear hDim φ hφM hφ h hh hLp hEn hLarge hpkg
  obtain ⟨P⟩:=hpkg
  have hK0:0<K:=by linarith
  have hS:1≤P.S:=by linarith [P.S_lower]
  let B₁:=projectionPhysicalB1 δ₀ K H P.S P.U (τ/100) e
  let B₂:=projectionPhysicalB2 δ₀ Cg K H P.S P.U (μ.real E₀) (τ/100) (τ/100) d e
  let E:=selectedPairSets P.B P.G P.code P.n
  let R:=fun i=>projectionRetained (μ.restrict (E i)) (deriv φ (T.plusMidpoint P.n i)) P.S (2*(K/P.S)^2) B₁ B₂ P.N (E i)
  have hRet:=hHalf T hBranch μ E₀ P.B hE₀ P.B_meas P.B_sub o hQ hM P.F P.G P.code P.n P.pairs P.pairs_sub P.G_meas P.code_meas
    φ Cphase hφ hCV P.ν_bound P.g.1 P.g_depth P.G_valid P.g.2.2 P.G_mod H P.A P.S P.U P.Dloss R₀ hH P.A_eq P.A_large P.A_S
    hS P.S_upper P.U_pos P.Dloss_pos P.Dloss_log hR₀ P.N P.N_log hBound hLinear hDim P.cap1 P.cap2 P.count_upper P.mass_upper P.mass_lower
  have hBP:=projectionPhysicalB_positive (κ:=τ/100) (ζ:=τ/100) (d:=d) (e:=e) (S:=P.S) hδ hCg hK0 hH (by linarith only [hS]) P.U_pos hM
  have hE:=hEnergy T μ P.F P.g P.F_group P.n P.pairs P.pairs_sub P.B P.G P.code P.B_meas P.G_meas P.code_meas φ hφM hφ h hh hLp hEn
    P.S B₁ B₂ P.a₁ R₀ P.S_eq P.S_lower hBP.1 hBP.2.le P.a₁_lower hR₀ P.ν_bound
    (fun z hz=>⟨(hBound z (P.B_sub hz)).1,hTime z (P.B_sub hz)⟩) P.P_low P.P_max P.N P.N_top
  have hMass:P.U*μ.real E₀/(2*P.Dloss)≤∑i∈P.pairs,μ.real (R i):=by
    have H:=div_le_div_of_nonneg_right P.mass_lower (by norm_num:0≤(2:ℝ))
    rw [div_div,mul_comm P.Dloss] at H
    exact H.trans hRet
  have hA₁:0<P.a₁:=(Real.rpow_pos_of_pos hK0 _).trans_le P.a₁_lower
  have H:=hScalar H P.A P.S P.U (μ.real E₀) lam P.a₁ P.Dloss P.Lamp _ hH hHlb
    (by rw [P.A_eq];exact T.scale_pos _) hS P.S_upper P.A_S P.U_pos hM hlam hA₁.le P.Dloss_pos P.Dloss_log P.Lamp_nonneg P.Lamp_log
    P.U_count P.amp hMass hE
  exact (not_lt_of_ge hLarge.le) H

end R532.CFJLZSelection
