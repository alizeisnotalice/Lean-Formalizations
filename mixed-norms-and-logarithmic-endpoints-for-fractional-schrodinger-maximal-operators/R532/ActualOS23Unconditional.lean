module
public import R532.ActualABCSignedReal
public import R532.ActualOS23ADFromProjection
public import R532.OS23.ProjectionCor49Endpoints

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem actual_OS23_strongABC_all:StrongABCAll:=by
  intro α β γ hβ hβα hα hγ hγ1 hSum
  obtain ⟨χ,hχ,_,N,hN⟩:=abc_strong_signed_real hβ hβα hα hγ hγ1 hSum
  refine ⟨χ,hχ,N,?_⟩
  intro n hn A hA hAc hSep B C hB hC hBg hCg hBb hCb hBnc hCnc
  exact hN n hn A hA hAc hSep B C hB hC hBb (fun c hc=>abs_le.mpr (hCb c hc)) hBg hCg hBnc hCnc

/-- The real fixed-dimension projection theorem, including both
endpoints, with no asymmetric-ABC or weak-gain assumption. -/
theorem actual_OS23_cor49 {s t η:ℝ}(hs:0<s)(hst:s ≤ t)(hst2:t ≤ 2-s)(hη:0<η):
    ProjectionProperty s t ((t-s)/2+η):=
  actual_projection_cor49_endpoint_of_abc actual_OS23_strongABC_all hs hst hst2 hη

theorem actual_OS23_projection_family {s η:ℝ}(hs:0<s)(hη:0<η):
    os23PositivePointwise s η:=by
  intro t ht
  exact actual_OS23_cor49 hs ht.1 ht.2 hη

/-- Actual dimension-uniform AD branch (OS23 Thm 5.7 in the middle
range), the exact callback consumed by the RW multiscale theorem. -/
theorem actual_OS23_AD {s ε:ℝ}(hs:0<s)(hs1:s<1)(hε:0<ε):
    os23ADInput s ε:=
  os23_AD_of_projection hs hs1 hε (fun η hη=>actual_OS23_projection_family hs hη)

end
end R532.OS29
