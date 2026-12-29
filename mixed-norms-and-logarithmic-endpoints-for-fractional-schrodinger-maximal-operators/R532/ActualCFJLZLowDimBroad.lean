module
public import R532.ActualCFJLZLowDimBroadScalar

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

/-- Real smaller-scale broadness of the same finitely retained physical
frequency datum. The large piece and heavy score are the literal
conclusions obtained from the records, not new frequency data. -/
theorem cfjlzLowDim_actual_broad (b₀ L V ω₀ B b b' u v γ γ₀:ℝ)
    (hb₀:0<b₀)(hL:0<L)(hV:0≤V)(hω:0<ω₀)(hB:0≤B)
    (hb':0<b')(hb'1:b'≤1)(hb:b≤b'/2)(hu:0<u)(hv:v>γ₀+u/2)
    (hγ₀:0<γ₀)(hγ:γ₀<γ)(hGap:u/2<b'*(γ-γ₀)/2)(h95:γ₀+u/2<95)
    (Cphase Ctest:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤Cphase j)(hCT:∀j,0≤Ctest j)(hCT0:1≤Ctest 0)
    (hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)(hVphase:Cphase 1≤V):
    ∃N:ℕ,1<N∧20≤ω₀*N∧∃Cparent:ℕ→ℝ,(∀j,0<Cparent j)∧
      ∀ᶠ K:ℝ in atTop,∀(T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
        (hEn:(∫ξ,‖h ξ‖^2)≤B^2)(a:ℝ)(hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)
        (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ),
        16≤T.H→T.H≤K→K^b₀/L≤T.H→
        ∀(o z z₀ q:Plane),|z.2|≤K^2→gridKey o (K^2/T.H) z=gridKey o (K^2/T.H) z₀→
        ∀(D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)(P:FrequencyNode)(hP:T.validNode P)
        (lam:ℝ),K^(-5:ℝ)≤lam→
        z∈actualBroadSet φ h (halfOpenSquare q (K^2)) K b γ Cparent→
        ‖actualPhaseEvolution φ h (fun _=>1) z‖≤2*lam→
        2*K^(-u/2)*lam≤‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T P ξ:ℂ)) z‖→
        (∑I∈D.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty),T.intervalScore φ h I z)≤K^(-v)*lam→
          let hP' :=cfjlzSmallFrequency o T h (K^2/T.H) V ω₀ φ D P z₀
          let k:=K/Real.sqrt T.H
          K^(-u/2)*lam≤‖actualPhaseEvolution φ hP' (fun _=>1) z‖∧
            z∈actualBroadSet φ hP' (gridSquareAt o (K^2/T.H) z₀) k b' γ₀ Ctest:=by
  obtain ⟨N,hN,hNω,C,hCpos,hApprox⟩:=cfjlzLowDim_piece_approximation b₀ L V ω₀ B hb₀ hL hV hω hB Cphase Ctest c hC hCT hC₀ hC₁ hVphase
  obtain ⟨F,hF,hTests⟩:=parentProductBroad_tests Ctest hCT
  refine ⟨N,hN,hNω,F,hF,?_⟩
  filter_upwards [hApprox,cfjlzLowDim_broad_scalar C u v γ γ₀ b' hCpos.le hu hv hγ₀ hγ hb' hGap h95,
    eventually_ge_atTop (2:ℝ)] with K hApprox hScalar hK T h hh hLp hEn a hSupp φ hφM hφ hH hHK hHlb o z z₀ q hTime hGrid D hD P hP lam hLam hBroad hAmp hLarge hScore
  dsimp only
  let W:=K^2/T.H
  let k:=K/Real.sqrt T.H
  let f:=cfjlzSmallFrequency o T h W V ω₀ φ D P z₀
  have hK0:0<K:=by linarith
  have hLam0:0<lam:=(Real.rpow_pos_of_pos hK0 _).trans_le hLam
  have hW:0<W:=by unfold W;positivity [T.H_pos]
  have hSc:=parentBroad_scale_sqrt K T.H b b' (by linarith) (by linarith) hHK hb' hb
  change 1≤k∧k≤K∧k^(-b')≤K^(-b'/2)∧k^(-b')≤K^(-b) at hSc
  have hOneD:∀j≤N,∀ξ:ℝ,‖iteratedDeriv j (fun _:ℝ=>(1:ℂ)) ξ‖≤Ctest j*k^j:=by
    intro j hj ξ
    by_cases H:j=0
    · subst j;simpa using hCT0
    · simp [iteratedDeriv_const,H]
      exact mul_nonneg (hCT j) (pow_nonneg (by linarith [hSc.1]) _)
  have hOneI:Integrable (deriv (fun _:ℝ=>(1:ℂ))):=by simp [deriv_const]
  have hOneL:(∫ξ,‖deriv (fun _:ℝ=>(1:ℂ)) ξ‖)≤Ctest 0:=by simp [deriv_const,hCT 0]
  have hApprox1:=hApprox T h hh hLp hEn a hSupp φ hφM hφ (fun _=>1) contDiff_const W k hH hHK hHlb rfl hSc.1 hSc.2.1
    hOneD (fun ξ=>by simpa using hCT0) hOneI hOneL
    o z z₀ hTime hGrid D hD P hP lam v hLam0.le hScore
  have hSR:K⁻¹≤K^(-b'/2):=by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hErr: C*K^(-v)*lam+K^(-100:ℝ)≤K^(-u/2)*lam:=(hScalar lam hLam K⁻¹ le_rfl hSR).1
  have hLower:K^(-u/2)*lam≤‖actualPhaseEvolution φ f (fun _=>1) z‖:=by
    have H:=norm_sub_norm_le (actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T P ξ:ℂ)) z)
      (actualPhaseEvolution φ f (fun _=>1) z)
    simp only [one_mul] at hApprox1
    linarith only [H,hLarge,hApprox1,hErr]
  refine ⟨hLower,?_,?_⟩
  · unfold gridSquareAt
    rw [←hGrid]
    exact mem_gridSquareAt o hW z
  · intro m r hm
    have hT:=hTests K k b b' hSc.1 hSc.2.1 hSc.2.2.2 T hHK P hP m r hm
    have hParent:=hBroad.2 _ _ hT.2
    have hErrM:=hApprox T h hh hLp hEn a hSupp φ hφM hφ m hm.smooth W k hH hHK hHlb rfl hSc.1 hSc.2.1
      (fun j _ ξ=>hm.derivativeSup j ξ) (fun ξ=>by simpa using hm.derivativeSup 0 ξ)
      (by simpa only [zero_add,iteratedDeriv_one] using (hm.derivativeL1 0).1)
      (by simpa only [zero_add,iteratedDeriv_one,pow_zero,mul_one] using (hm.derivativeL1 0).2)
      o z z₀ hTime hGrid D hD P hP lam v hLam0.le hScore
    have hParent':‖actualPhaseEvolution φ h (fun ξ=>m ξ*(treePartitionMultiplier T P ξ:ℂ)) z‖≤2*r^γ*lam:=by
      apply hParent.trans
      exact (mul_le_mul_of_nonneg_left hAmp (Real.rpow_nonneg ((inv_nonneg.mpr hK0.le).trans hT.1.scaleLower) _)).trans_eq (by ring)
    have hScalar':= (hScalar lam hLam r hT.1.scaleLower (hm.scaleUpper.trans hSc.2.2.1)).2
    have H:=norm_sub_norm_le (actualPhaseEvolution φ f m z)
      (actualPhaseEvolution φ h (fun ξ=>m ξ*(treePartitionMultiplier T P ξ:ℂ)) z)
    rw [norm_sub_rev] at H
    calc
      ‖actualPhaseEvolution φ f m z‖≤2*r^γ*lam+C*K^(-v)*lam+K^(-100:ℝ):=by linarith only [H,hParent',hErrM]
      _≤r^γ₀*(K^(-u/2)*lam):=hScalar'
      _≤_:=mul_le_mul_of_nonneg_left hLower (Real.rpow_nonneg ((inv_nonneg.mpr hK0.le).trans hT.1.scaleLower) _)

end R532.CFJLZSelection
