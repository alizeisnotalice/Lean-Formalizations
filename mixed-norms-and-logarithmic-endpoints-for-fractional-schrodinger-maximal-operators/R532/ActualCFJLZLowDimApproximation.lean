module
public import R532.ActualCFJLZLowDimTailEventually

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

/-- Exact local comparison of the physical retained packet sum and the
parent piece. All discarded modes are estimated by the actual tail
bound, while removed frequency intervals use the original Stieltjes
score. No independent frequency datum is chosen. -/
theorem cfjlzLowDim_piece_approximation (b L V ω₀ B:ℝ)(hb:0<b)(hL:0<L)(hV:0≤V)(hω:0<ω₀)(hB:0≤B)
    (Cphase Ctest:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤Cphase j)(hCT:∀j,0≤Ctest j)
    (hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)(hVphase:Cphase 1≤V):
    ∃N:ℕ,1<N∧20≤ω₀*N∧∃C:ℝ,0<C∧
      ∀ᶠ K:ℝ in atTop,∀(T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
        (hEn:(∫ξ,‖h ξ‖^2)≤B^2)(a:ℝ)(hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)
        (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)
        (W k:ℝ),16≤T.H→T.H≤K→K^b/L≤T.H→W=K^2/T.H→1≤k→k≤K→
        (∀j≤N,∀ξ,‖iteratedDeriv j m ξ‖≤Ctest j*k^j)→
        (∀ξ,‖m ξ‖≤Ctest 0)→Integrable (deriv m)→(∫ξ,‖deriv m ξ‖)≤Ctest 0→
        ∀(o z z₀:Plane),|z.2|≤K^2→gridKey o W z=gridKey o W z₀→
        ∀(D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)(P:FrequencyNode)(hP:T.validNode P)
          (lam v:ℝ),0≤lam→
          (∑I∈D.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty),T.intervalScore φ h I z)≤K^(-v)*lam→
          ‖actualPhaseEvolution φ h (fun ξ=>m ξ*(treePartitionMultiplier T P ξ:ℂ)) z-
            actualPhaseEvolution φ (cfjlzSmallFrequency o T h W V ω₀ φ D P z₀) m z‖≤
            C*K^(-v)*lam+K^(-100:ℝ):=by
  obtain ⟨N,hN,hNω,hTail⟩:=cfjlzDiscardedTail_eventually b L V ω₀ B hb hL hV hω hB Cphase Ctest c hC hCT hC₀ hC₁ hVphase
  obtain ⟨A,hA,hHeavy⟩:=cfjlzHeavyIntersection_budget
  let C:=A*Ctest 0+1
  refine ⟨N,hN,hNω,C,by unfold C;positivity [hCT 0],?_⟩
  filter_upwards [hTail,eventually_ge_atTop (1:ℝ)] with K hTail hK T h hh hLp hEn a hSupp φ hφM hφ m hm W k hH hHK hHK' hWdef hk hkK hMD hSup hDer hL1 o z z₀ hTime hGrid D hD P hP lam v hlam hScore
  have hW:0<W:=by rw [hWdef];positivity [T.H_pos,show 0<K by linarith]
  have hInt:=compact_frequency_integrable h hLp hSupp
  have hE:=cfjlzFreeKeys_decomposition_evolution T D hD P φ h hφM hh hInt m hm.continuous.measurable (Ctest 0) (hCT 0) hSup z
  have hFree:=cfjlzKeyMultiplier_evolution T (cfjlzFreeKeys T D P) φ h hφM hh hInt m hm.continuous.measurable (Ctest 0) (hCT 0) hSup z
  have hSmall:=cfjlzSmallFrequency_evolution o T h hW V ω₀ φ hφM m hm.continuous D P z₀ z
  have hSub:cfjlzFreeKeys T D P⊆T.freqKeys:=by
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hEq:∀i,cfjlzRetainedAt o T W V ω₀ φ i z₀=cfjlzRetainedAt o T W V ω₀ φ i z:=by
    intro i
    unfold cfjlzRetainedAt
    rw [hGrid]
  simp_rw [hEq] at hSmall
  have hT:=hTail T h hh hLp hEn φ hφM hφ m hm W k hH hHK hHK' hWdef hk hkK hMD o z hTime
    (cfjlzFreeKeys T D P) hSub
  have hHv:=hHeavy T D hD P hP φ h hφM hh hLp B hB hEn m (hm.of_le (by simp)) (Ctest 0) (hCT 0) hSup hDer hL1 z
  rw [hE,hFree,hSmall,add_sub_right_comm,←Finset.sum_sub_distrib]
  calc
    _≤‖∑i∈cfjlzFreeKeys T D P,(actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z-
        ∑l∈cfjlzRetainedAt o T W V ω₀ φ i z,actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z)‖+
        ‖∑I∈maximalFrequencyRecords T D,actualPhaseEvolution φ h (fun ξ=>m ξ*(treeIntersectionMultiplier T I P ξ:ℂ)) z‖:=norm_add_le _ _
    _≤K^(-100:ℝ)+A*Ctest 0*(K^(-v)*lam):=add_le_add ((norm_sum_le _ _).trans hT)
      (hHv.trans (mul_le_mul_of_nonneg_left hScore (mul_nonneg hA.le (hCT 0))))
    _≤_:=by
      unfold C
      nlinarith only [mul_nonneg (Real.rpow_nonneg (show 0≤K by linarith) (-v)) hlam]

end R532.CFJLZSelection
