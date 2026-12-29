module
public import R532.ActualOSProductBSGLedger
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual triple intersection produces a true restricted real addition
graph at the three fixed physical directions, followed by the fully
proved finite grid BSG theorem. No projection gain assumed. -/
theorem osProduct_BSG_actual {δ L M d:ℝ}(hδ:0 < δ)(hL:1000 ≤ L)(hM:0 < M)(hd:0 < d)(hd1:d ≤ 1)
    (u v w:ℕ)(hu:δ*(u:ℝ) ≤ 1)(hSep:d ≤ |δ*(u:ℝ)-δ*(v:ℝ)|)(hdL:1/L ≤ d)
    (hwv:v≠w)(hRatio:osSlopeRatio u v w≠0)
    (hRat:|osSlopeRatio u v w| ≤ L)(hRatInv:|(osSlopeRatio u v w)⁻¹| ≤ L)
    (hFac:|osSlopeFactor u v w| ≤ L)
    (U V W S:Finset (ℤ × ℤ))(hU:S⊆U)(hV:S⊆V)(hW:S⊆W)
    (hSize:M^2 ≤ L*(S.card:ℝ))
    (hUsize:spN δ (osAxisSet δ u U) ≤ L*M)
    (hVsize:spN δ (osAxisSet δ v V) ≤ L*M)
    (hWsize:spN δ (W.image (osProductProj δ w)) ≤ L*M):
    ∃X'⊆osAxisSet δ u U,∃Y'⊆osAxisSet δ v V,
      M ≤ L^150*spN δ X' ∧ M ≤ L^150*spN δ Y' ∧
      spN δ (X'+ spDil (osSlopeRatio u v w) Y') ≤ L^150*M:=by
  let ll:=osSlopeRatio u v w
  let X:=osAxisSet δ u U
  let Y:=osAxisSet δ v V
  let B:=spDil ll Y
  let G:=S.image (osMixedPair δ ll u v)
  let E:ℤ→ℤ→Prop:=fun a b=>(a,b)∈G
  let R:=bsgRestrictedSum (spGrid δ X) (spGrid δ B) E
  have hL0:0 < L:=by linarith
  have hL1:1 ≤ L:=by linarith
  have hF:(S.card:ℝ)≤(3*(2+|ll⁻¹|)/d+1)^2*(G.card:ℝ):=by
    dsimp[ll,G]
    have H := osProduct_axes_fiber (r:=2+|(osSlopeRatio u v w)⁻¹|) hδ hd hd1 (by positivity) u v hu hSep S
      (osMixedPair δ (osSlopeRatio u v w) u v)
      (fun p hp q hq h=>osMixedPair_close hδ hRatio u v p q h)
    convert H using 2
    congr 1
    apply congrArg (Finset.card : Finset (ℤ × ℤ)→ℕ)
    ext z
    simp only [Finset.mem_image]
  have hId:d⁻¹ ≤ L:=by
    rw [←one_div]
    apply (div_le_iff₀ hd).2
    have H:1 ≤ d*L:=by
      have H':= (div_le_iff₀ hL0).1 hdL
      simpa only [one_mul] using H'
    linarith
  have hA:3*(2+|ll⁻¹|)/d+1 ≤ 7*L^2:=by
    rw [div_eq_mul_inv]
    have H1:2+|ll⁻¹| ≤ 2*L:=by dsimp[ll];linarith only [hRatInv,hL]
    have H2:=mul_le_mul (mul_le_mul_of_nonneg_left H1 (by norm_num:0 ≤ (3:ℝ))) hId (by positivity) (by positivity)
    nlinarith only [H2,sq_nonneg (L-1),hL]
  have hBnd:(3*(2+|ll⁻¹|)/d+1)^2 ≤ L^5:=by
    calc
      _ ≤ (7*L^2)^2:=pow_le_pow_left₀ (by positivity) hA _
      _=49*L^4:=by ring
      _ ≤ L*L^4:=mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _=_:=by ring
  have hG:M^2 ≤ L^6*(G.card:ℝ):=by
    calc
      _ ≤ L*(S.card:ℝ):=hSize
      _ ≤ L*((3*(2+|ll⁻¹|)/d+1)^2*(G.card:ℝ)):=by gcongr
      _ ≤ L*(L^5*(G.card:ℝ)):=by gcongr
      _=_:=by ring
  have hGraph:(G.card:ℝ) ≤ spN δ X*spN δ B:=by
    have hS:G⊆(spGrid δ X) ×ˢ (spGrid δ B):=osMixedPair_support hδ u v U V S hU hV
    unfold spN
    exact_mod_cast (Finset.card_le_card hS).trans_eq (Finset.card_product _ _)
  have hLsq:2*|ll|+3 ≤ L^2:=by dsimp[ll];nlinarith only [hRat,hL,sq_nonneg (L-2)]
  have hBu:spN δ B ≤ L^3*M:=by
    calc
      _ ≤ (2*|ll|+3)*spN δ Y:=spN_dil_upper hδ ll Y
      _ ≤ L^2*(L*M):=mul_le_mul hLsq hVsize (spN_nonneg _ _) (by positivity)
      _=_:=by ring
  obtain ⟨hXl,hBl,hDense⟩:=osBSG_masses hL1 hM (spN_nonneg δ X) (spN_nonneg δ B) hUsize hBu hG hGraph
  have hX:X.Nonempty:=by
    by_contra! hn
    rw [hn] at hXl
    simp [spN,spGrid] at hXl
    linarith
  have hB:B.Nonempty:=by
    by_contra! hn
    rw [hn] at hBl
    simp [spN,spGrid] at hBl
    linarith
  have hD0:0 < (L^10)⁻¹:=by positivity
  have hD1:(L^10)⁻¹ ≤ 1:=by rw [←one_div];exact (div_le_iff₀ (by positivity)).2 (by simpa using one_le_pow₀ hL1 (n:=10))
  have hDense':(L^10)⁻¹*spN δ X*spN δ B ≤ bsgEdgeCount (spGrid δ X) (spGrid δ B) E:=by
    rw [show bsgEdgeCount (spGrid δ X) (spGrid δ B) E=((G.card:ℝ)) from osMixedPair_edge_count hδ u v U V S hU hV]
    exact hDense
  obtain ⟨X',B',hXsub,hBsub,hXlow,hBlow,hSum⟩:=
    spGrid_restricted_BSG δ X B E hX hB hD0 hD1 hDense'
  obtain ⟨Y',hYsub,hYeq⟩:=spDil_lift_subset hRatio Y B' hBsub
  have hYlow:spN δ B' ≤ L^2*spN δ Y':=by
    rw [←hYeq]
    exact (spN_dil_upper hδ ll Y').trans (mul_le_mul_of_nonneg_right hLsq (spN_nonneg _ _))
  have hR: (R.card:ℝ) ≤ L^5*M:=by
    have H:=osMixedPair_restricted_count hδ u v w hwv U V W S hU hV hW
    change (R.card:ℝ) ≤ _ at H
    have H1:7+2*|ll| ≤ L^2:=by dsimp[ll];nlinarith only [hRat,hL,sq_nonneg (L-2)]
    have H2:2*|osSlopeFactor u v w|+3 ≤ L^2:=by nlinarith only [hFac,hL,sq_nonneg (L-2)]
    calc
      _ ≤ _:=H
      _ ≤ L^2*L^2*(L*M):=mul_le_mul (mul_le_mul H1 H2 (by positivity) (by positivity)) hWsize (spN_nonneg _ _) (by positivity)
      _=_:=by ring
  obtain ⟨hx,hy,hz⟩:=osBSG_losses hL hM (spN_nonneg δ X) (spN_nonneg δ B)
    (spN_nonneg δ X') (spN_nonneg δ B') (spN_nonneg δ Y') (spN_nonneg δ (X'+B'))
    hUsize hBu hG hGraph (by positivity:(0:ℝ) ≤ R.card) hR hXlow hBlow hYlow hSum
  refine ⟨X',hXsub,Y',hYsub,hx,hy,?_⟩
  rw [hYeq]
  exact hz

end
end R532
