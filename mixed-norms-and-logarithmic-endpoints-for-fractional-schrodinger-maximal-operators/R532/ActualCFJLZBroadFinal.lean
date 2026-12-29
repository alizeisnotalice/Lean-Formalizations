module
public import R532.ActualCFJLZBroadInductionStep

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Finite descent of the actual broad exponent, starting from B(2).
The exact incidence estimate (2.8) is isolated as the single outstanding
external theorem interface, not assumed in an unconditional final claim. -/
theorem actual_CFJLZ_prop22_of_incidence (D:ℝ)(hD:0<D)(Cphase:ℕ→ℝ)(c:ℝ)(hc:0<c)
    (hCphase:∀j,0≤Cphase j)(hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)
    (hInc:CFJLZAllIncidence (Cphase 1)):CFJLZBroadProperty D Cphase c:=by
  let D₀:=min (D/2) (1/20)
  have hD₀:0<D₀:=lt_min (by positivity) (by norm_num)
  have hD₀':D₀<1/10:=(min_le_right _ _).trans_lt (by norm_num)
  have hD₀D:D₀≤D:=(min_le_left _ _).trans (by linarith)
  obtain ⟨P⟩:=exists_BroadFixedParameters hD₀ hD₀'
  let s:=P.c₀/2
  have hs:0<s:=by dsimp [s];positivity [P.c₀_pos]
  have hAll:∀n:ℕ,CFJLZBroadProperty (max D₀ (2-(n:ℝ)*s)) Cphase c:=by
    intro n
    induction n with
    | zero=>
      apply actual_broad_property_monotone (D:=2) (by simp [show D₀≤2 by linarith]) Cphase c
      exact actual_broad_property_base Cphase c
    | succ n ih=>
      have H:=actual_broad_induction_step hD₀ hD₀' P (max D₀ (2-(n:ℝ)*s)) (le_max_left _ _)
        Cphase c hc hCphase hC₀ hC₁ hInc ih
      apply actual_broad_property_monotone _ Cphase c H
      change max D₀ (2-(n:ℝ)*s)-s≤max D₀ (2-((n+1:ℕ):ℝ)*s)
      by_cases h:D₀≤2-(n:ℝ)*s
      · rw [max_eq_right h,Nat.cast_add,Nat.cast_one]
        apply le_trans (le_of_eq ?_) (le_max_right _ _)
        ring
      · rw [max_eq_left (le_of_not_ge h)]
        exact (sub_le_self _ hs.le).trans (le_max_left _ _)
  obtain ⟨n,hn⟩:=exists_nat_gt (2/s)
  have hNS:2<(n:ℝ)*s:=(div_lt_iff₀ hs).mp hn
  have hStop:2-(n:ℝ)*s≤D₀:=by linarith
  have H:=hAll n
  rw [max_eq_left hStop] at H
  exact actual_broad_property_monotone hD₀D Cphase c H

/-- Extend the physical broad estimate from finite measures to all positive
Borel measures satisfying the actual box bound; the original broad support
is in one finite-mass box, so no global finiteness is imposed. -/
theorem actual_CFJLZ_prop22_local_measure_of_incidence (D:ℝ)(hD:0<D)(Cphase:ℕ→ℝ)(c:ℝ)(hc:0<c)
    (hCphase:∀j,0≤Cphase j)(hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)
    (hInc:CFJLZAllIncidence (Cphase 1))(a:ℝ)(ha:a∈Ioo (1:ℝ) (5/4))(γstar:ℝ)(hγstar:0<γstar):
    ∃γ∈Ioc (0:ℝ) γstar,∃b∈Ioo (0:ℝ) 1,∃Cb>0,∃Ctest:ℕ→ℝ,(∀j,0<Ctest j)∧
      ∀(K:ℝ),2≤K→∀(o:Plane)(μ:Measure Plane),
      (∀x s,1≤s→μ (closedSquare x s)≤ENNReal.ofReal s)→
      ∀(φ:ℝ→ℝ)(h:ℝ→ℂ),Measurable φ→ActualCFJLZPhaseClass Cphase c φ→
      Measurable h→MemLp h 2 volume→(∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)→
      (∫z in actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest,
        ‖actualPhaseEvolution φ h (fun _=>1) z‖^3 ∂μ)^(2/3:ℝ)≤Cb*K^D*(∫ξ,‖h ξ‖^2):=by
  obtain ⟨γ,hγ,b,hb,Cb,hCb,Ctest,hC,hBound⟩:=
    actual_CFJLZ_prop22_of_incidence D hD Cphase c hc hCphase hC₀ hC₁ hInc a ha γstar hγstar
  refine ⟨γ,hγ,b,hb,Cb,hCb,Ctest,hC,?_⟩
  intro K hK o μ hMu φ h hφM hφ hh hLp hSupp
  let Q:=closedSquare o (K^2)
  have hQ:MeasurableSet Q:=(isClosed_Icc.prod isClosed_Icc).measurableSet
  have hQf:μ Q<∞:=(hMu o (K^2) (by nlinarith)).trans_lt ENNReal.ofReal_lt_top
  let μ':Measure Plane:=μ.restrict Q
  letI:IsFiniteMeasure μ':=⟨by simpa [μ',Measure.restrict_apply MeasurableSet.univ] using hQf⟩
  have hMu':∀x s,1≤s→μ'.real (closedSquare x s)≤s:=by
    intro x s hs
    unfold Measure.real
    have H:μ' (closedSquare x s)≤ENNReal.ofReal s:=(Measure.restrict_le_self _).trans (by exact hMu x s hs)
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) H
  have H:=hBound K hK o μ' hMu' φ h hφM hφ hh hLp hSupp
  let E:=actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest
  have hESub:E⊆Q:=fun z hz=>Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self hz.1
  have hE:MeasurableSet E:=actualBroadSet_measurable φ h hφM hh (compact_frequency_integrable h hLp hSupp)
    _ (measurableSet_Ico.prod measurableSet_Ico) K b γ Ctest (fun j=>(hC j).le)
  change (∫z in E,‖actualPhaseEvolution φ h (fun _=>1) z‖^3 ∂μ')^(2/3:ℝ)≤_ at H
  change (∫z in E,‖actualPhaseEvolution φ h (fun _=>1) z‖^3 ∂μ)^(2/3:ℝ)≤_
  rw [show μ'.restrict E=μ.restrict E by change (μ.restrict Q).restrict E=μ.restrict E; rw [Measure.restrict_restrict hE,Set.inter_eq_left.mpr hESub]] at H
  exact H

end R532.CFJLZSelection
