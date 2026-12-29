module
public import R532.ActualWWGlobalBlockLarge
public import R532.ActualWWGlobalCoarseBuild

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 7000000

def wwGlobalCBigGamma (d D C d₂ Γ K β:ℝ):ℝ:=4*d₂*(2*C+1)*(Γ/d^β)/K*D^β
def wwGlobalCSmallGamma (R D C A θ:ℝ):ℝ:=5*(2*C+1)*A*(D/R)^θ
def wwGlobalCRelative (C d₁ d₂ B L:ℝ):ℝ:=4*d₂*(2*C+1)*B*L/d₁
def wwGlobalCRowThreshold (M L K d₁:ℝ):ℝ:=d₁*M/(L*K)

/-- Global C transfer: after actual local hereditary pruning and
restoration of the aligned rectangular cells, assemble all the true
rows on the same original lines. Fine occupancy stays a lower bound
on every retained physical coarse cell. Large radii are transferred
from the original reference row via the full common fibres; small
radii use the hereditary local NC, not a K1/K2 global-cardinality
comparison. The lower row count uses the actually retained Y. -/
theorem wwGlobal_caseC_rows {n j k M K:ℕ}{C C' β s θ Γ ρ B L d₁ d₂ A H:ℝ}
    (hC:0 ≤  C)(hβ:0 ≤  β)(hβ1:β ≤ 1)(hs:0 ≤  s)(hs1:s ≤ 1)(hθ:0 ≤  θ)(hθβ:θ ≤  β)
    (hΓ:0 ≤  Γ)(hB:0 ≤  B)(hL:0<L)(hK:0<K)(hd₁:0<d₁)(hd₂:0 ≤  d₂)(hA:0 ≤  A)
    (D:NiceConfig (n+j+k) 0 1 C M)(P:Finset GridPoint)(hP:P⊆D.P)
    (F Y Q:GridPoint → Finset TubeLabel)(W:GridPoint → TubeLabel → Finset TubeLabel)
    (hF:∀p ∈ P,F p⊆D.rows p)(hY:∀p ∈ P,Y p⊆F p)
    (hQ:∀p ∈ P,Q p⊆(F p).image (coarseLabel (j+k)))
    (hCover:∀p ∈ P,∀T ∈ Y p,coarseLabel (j+k) T ∈ Q p)
    (hMass:∀p ∈ P,(M:ℝ) ≤  L*(Y p).card)
    (hUniform:∀p ∈ P,∀i ∈ wwGlobalParentSlopes (j+k) (F p),((F p).filter (fun T=>(coarseLabel (j+k) T).1=i)).card=K)
    (hAbs:∀p ∈ P,∀a r:ℝ,delta (n+j+k) ≤  r → (((D.rows p).filter (fun T=>|gridX (delta (n+j+k)) T-a| ≤  r)).card:ℝ) ≤  Γ*(r/delta (n+j+k))^β)
    (hRel:∀p ∈ P,∀a r:ℝ,ρ ≤  r → (((D.rows p).filter (fun T=>|gridX (delta (n+j+k)) T-a| ≤  r)).card:ℝ) ≤  B*r^s*(D.rows p).card)
    (hParent:∀p ∈ P,∀q ∈ Q p,∀v ∈ W p q,coarseLabel j v=q)
    (hCount:∀p ∈ P,∀q ∈ Q p,d₁ ≤ ((W p q).card:ℝ)∧((W p q).card:ℝ) ≤  d₂)
    (hNear:∀p ∈ P,∀q ∈ Q p,∀v ∈ W p q,incidence (delta (n+j)) C' (coarseLabel k p) v∧|gridX (delta (n+j)) v| ≤ 1)
    (hDense:∀p ∈ P,∀q ∈ Q p,∀v ∈ W p q,H ≤ ((tubeFiber k D.U v).card:ℝ))
    (hLocal:∀p ∈ P,∀q ∈ Q p,∀a r:ℝ,delta (n+j) ≤  r → r ≤  delta n → 
      (((W p q).filter (fun v=>|gridX (delta (n+j)) v-a| ≤  r)).card:ℝ) ≤  A*(r/delta n)^θ):
    Nonempty (WWGlobalCoarseRowInput (n+j) k s β
      (wwGlobalCBigGamma (delta (n+j+k)) (delta (n+j)) (C+4) d₂ Γ K β+
        wwGlobalCSmallGamma (delta n) (delta (n+j)) (C+4) A θ)
      (max ρ (delta n)) (wwGlobalCRelative (C+4) d₁ d₂ B L) C'
      (wwGlobalCRowThreshold M L K d₁) H P D.U):=by
  let d:=delta (n+j+k)
  let R:=delta n
  let Δ:=delta (n+j)
  have hd:0<d:=delta_pos _
  have hR:0<R:=delta_pos _
  have hΔ:0<Δ:=delta_pos _
  have hKp:0<(K:ℝ):=by exact_mod_cast hK
  let C₁:=C+4
  have hC₁:0 ≤  C₁:=by unfold C₁;linarith
  let J:=2*C₁+1
  have hJ:0 ≤  J:=by unfold J;linarith
  let V:=fun p=>(Q p).biUnion (W p)
  have hQNear:∀p ∈ P,∀q ∈ Q p,incidence R C₁ (coarseLabel (j+k) p) q:=by
    intro p hp q hq
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp (hQ p hp hq)
    have hI:=D.row_inc p (hP hp) T (hF p hp hT)
    exact coarse_incidence_general n (j+k) hC (by simpa [Nat.add_assoc] using D.P_box p (hP hp))
      (by simpa [Nat.add_assoc] using hI.2) (by simpa [Nat.add_assoc] using hI.1)
  let X:=wwGlobalCRowThreshold M L K d₁
  let Γbig:=wwGlobalCBigGamma d Δ C₁ d₂ Γ K β
  let Γsmall:=wwGlobalCSmallGamma R Δ C₁ A θ
  have hΓbig:0 ≤  Γbig:=by unfold Γbig wwGlobalCBigGamma;positivity
  have hΓsmall:0 ≤  Γsmall:=by unfold Γsmall wwGlobalCSmallGamma;positivity
  have hVmass:∀p ∈ P,X ≤ ((V p).card:ℝ):=by
    intro p hp
    have hYcard:=wwGlobal_retained_blocks (j+k) K (F p) (Y p) (Q p) (hY p hp) (hCover p hp) (hUniform p hp)
    have hYcardR:((Y p).card:ℝ) ≤ (K:ℝ)*(Q p).card:=by exact_mod_cast hYcard
    have hMbound:(M:ℝ) ≤  L*K*(Q p).card:=(hMass p hp).trans ((mul_le_mul_of_nonneg_left hYcardR hL.le).trans_eq (by ring))
    have hVbound:d₁*(Q p).card ≤ ((V p).card:ℝ):=by
      change _ ≤ (((Q p).biUnion (W p)).card:ℝ)
      rw [wwGlobal_nested_cells_card j (Q p) (W p) (hParent p hp),Nat.cast_sum]
      calc
        _=∑q ∈ Q p,d₁:=by simp [mul_comm]
        _ ≤ _:=Finset.sum_le_sum (fun q hq=>(hCount p hp q hq).1)
    apply (div_le_iff₀ (mul_pos hL hKp)).mpr
    calc
      _≤d₁*(L*K*(Q p).card):=mul_le_mul_of_nonneg_left hMbound hd₁.le
      _=d₁*(Q p).card*(L*K):=by ring
      _≤_:=mul_le_mul_of_nonneg_right hVbound (mul_nonneg hL.le hKp.le)
  refine ⟨⟨V,hVmass,?_,?_,?_,?_⟩⟩
  · intro p hp v hv
    obtain ⟨q,hq,hvW⟩:=Finset.mem_biUnion.mp hv
    exact hNear p hp q hq v hvW
  · intro p hp v hv
    obtain ⟨q,hq,hvW⟩:=Finset.mem_biUnion.mp hv
    exact hDense p hp q hq v hvW
  · intro p hp a r hr
    have hr0:0<r:=hΔ.trans_le hr
    by_cases hrr:R ≤  r
    · have hOrig:∀a r:ℝ,d ≤  r → (((D.rows p).filter (fun T=>|gridX (delta (n+(j+k))) T-a| ≤  r)).card:ℝ) ≤ (Γ/d^β)*r^β:=by
        intro a r hr
        have H':=hAbs p hp a r hr
        rw [Real.div_rpow (hd.le.trans hr) hd.le] at H'
        convert H' using 1
        · rw [congrArg delta (Nat.add_assoc n j k).symm]
        · ring
      have hRD:d ≤  R:=by change delta (n+j+k) ≤  delta n;rw [Nat.add_assoc];exact delta_add_le_left _ _
      have hBig:=wwGlobal_nested_large_transfer n j k K hC₁ hK hd₂ hβ hβ1 (show 0 ≤  Γ/d^β by positivity)
        _ (F p) (D.rows p) (Q p) (W p) (hF p hp) (hQ p hp) (hQNear p hp) (hUniform p hp)
        (hParent p hp) (fun q hq=>(hCount p hp q hq).2) hOrig a r hrr (hRD.trans hrr)
      have hPow:r^β=Δ^β*(r/Δ)^β:=by rw [Real.div_rpow hr0.le hΔ.le];field_simp [(Real.rpow_pos_of_pos hΔ β).ne']
      calc
        _ ≤ (4*d₂*J*(Γ/d^β)/K)*r^β:=hBig
        _=Γbig*(r/Δ)^β:=by rw [hPow];unfold Γbig wwGlobalCBigGamma;ring
        _ ≤ (Γbig+Γsmall)*(r/Δ)^β:=mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hΓsmall) (Real.rpow_nonneg (by positivity) _)
    · have hSmall:=wwGlobal_nested_window_small hC₁ hA _ (Q p) (W p) (hQNear p hp) (hParent p hp) (hLocal p hp) a r hr (le_of_not_ge hrr)
      have hPow:(r/R)^θ ≤ (Δ/R)^θ*(r/Δ)^β:=by
        have hE:r/R=(Δ/R)*(r/Δ):=by field_simp [hR.ne',hΔ.ne']
        rw [hE,Real.mul_rpow (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ((le_div_iff₀ hΔ).mpr (by simpa using hr)) hθβ) (Real.rpow_nonneg (by positivity) _)
      calc
        _ ≤ 5*J*A*(r/R)^θ:=hSmall
        _ ≤ 5*J*A*((Δ/R)^θ*(r/Δ)^β):=mul_le_mul_of_nonneg_left hPow (by positivity)
        _=Γsmall*(r/Δ)^β:=by unfold Γsmall wwGlobalCSmallGamma;ring
        _ ≤ (Γbig+Γsmall)*(r/Δ)^β:=mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hΓbig) (Real.rpow_nonneg (by positivity) _)
  · intro p hp U hU hUsize a r hr
    have hrR:R ≤  r:=(le_max_right _ _).trans hr
    have hrρ:ρ ≤  r:=(le_max_left _ _).trans hr
    have hr0:0<r:=hR.trans_le hrR
    have hOrig:∀a r:ℝ,ρ ≤  r → (((D.rows p).filter (fun T=>|gridX (delta (n+(j+k))) T-a| ≤  r)).card:ℝ) ≤ (B*M)*r^s:=by
      intro a r hr
      have H':=hRel p hp a r hr
      rw [D.row_card p (hP hp)] at H'
      convert H' using 1
      · rw [congrArg delta (Nat.add_assoc n j k).symm]
      · ring
    have hBig:=wwGlobal_nested_large_transfer n j k K hC₁ hK hd₂ hs hs1 (show 0 ≤  B*(M:ℝ) by positivity)
      _ (F p) (D.rows p) (Q p) (W p) (hF p hp) (hQ p hp) (hQNear p hp) (hUniform p hp)
      (hParent p hp) (fun q hq=>(hCount p hp q hq).2) hOrig a r hrR hrρ
    have hUbound:(d₁*(M:ℝ))/(L*K) ≤ (U.card:ℝ):=hUsize
    have hMbound:(M:ℝ) ≤  L*K*(U.card:ℝ)/d₁:=by
      apply (le_div_iff₀ hd₁).mpr
      have H':= (div_le_iff₀ (mul_pos hL hKp)).mp hUbound
      simpa [mul_comm,mul_left_comm,mul_assoc] using H'
    calc
      _ ≤ (((V p).filter (fun T=>|gridX Δ T-a| ≤  r)).card:ℝ):=by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hU)
      _ ≤ (4*d₂*J*(B*M)/K)*r^s:=hBig
      _ ≤ (4*d₂*J*(B*(L*K*(U.card:ℝ)/d₁))/K)*r^s:=by gcongr
      _=_:=by unfold wwGlobalCRelative;field_simp [hd₁.ne',hKp.ne'];ring

end
end R532.OS29
