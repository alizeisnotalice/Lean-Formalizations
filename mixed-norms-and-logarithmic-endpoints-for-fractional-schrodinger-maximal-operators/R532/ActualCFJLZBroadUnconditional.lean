module
public import R532.ActualCFJLZBroadFinal
public import R532.ActualWWCFJLZUnconditional

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal

/-- The literal incidence callback is discharged by the proved
Wang--Wu grid induction and the genuine Euclidean transfer. -/
theorem actual_CFJLZ_all_incidence {V:ℝ}(hV:0≤V):CFJLZAllIncidence V:=by
  intro d hd η hη
  obtain ⟨δ,cInc,hδ,hc,H⟩:=R532.OS29.actual_CFJLZ_lemma23 hd.1 hd.2 hη.1 hη.2 hV
  refine ⟨δ,cInc,hδ,hc,?_⟩
  intro δ' hδ' hδ'le
  exact H δ' hδ' hδ'le

theorem actual_CFJLZ_prop22 (D:ℝ)(hD:0<D)(Cphase:ℕ→ℝ)(c:ℝ)(hc:0<c)
    (hCphase:∀j,0≤Cphase j)(hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1):
    CFJLZBroadProperty D Cphase c:=
  actual_CFJLZ_prop22_of_incidence D hD Cphase c hc hCphase hC₀ hC₁ (actual_CFJLZ_all_incidence (hCphase 1))

theorem actual_CFJLZ_prop22_local_measure (D:ℝ)(hD:0<D)(Cphase:ℕ→ℝ)(c:ℝ)(hc:0<c)
    (hCphase:∀j,0≤Cphase j)(hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)
    (a:ℝ)(ha:a∈Ioo (1:ℝ) (5/4))(γstar:ℝ)(hγstar:0<γstar):
    ∃γ∈Ioc (0:ℝ) γstar,∃b∈Ioo (0:ℝ) 1,∃Cb>0,∃Ctest:ℕ→ℝ,(∀j,0<Ctest j)∧
      ∀(K:ℝ),2≤K→∀(o:Plane)(μ:Measure Plane),
      (∀ (x : Plane) (rad : ℝ), 1 ≤ rad → μ (closedSquare x rad) ≤ ENNReal.ofReal rad) →
      ∀(φ:ℝ→ℝ)(h:ℝ→ℂ),Measurable φ→ActualCFJLZPhaseClass Cphase c φ→
      Measurable h→MemLp h 2 volume→(∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)→
      (∫z in actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest,
        ‖actualPhaseEvolution φ h (fun _=>1) z‖^3 ∂μ)^(2/3:ℝ)≤Cb*K^D*(∫ξ,‖h ξ‖^2):=
  actual_CFJLZ_prop22_local_measure_of_incidence D hD Cphase c hc hCphase hC₀ hC₁
    (actual_CFJLZ_all_incidence (hCphase 1)) a ha γstar hγstar

end R532.CFJLZSelection
