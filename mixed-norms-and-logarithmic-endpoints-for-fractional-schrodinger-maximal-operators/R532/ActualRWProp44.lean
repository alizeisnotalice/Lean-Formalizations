module
public import R532.ActualRWCardinality

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def rwLogFactor (S n:ℕ):ℝ:=(8*(1+Real.logb 2 ((S^n:ℕ):ℝ)))^5

theorem rwScale_total_width {S:ℕ}(hS:1≤S)(n:ℕ):rwScale S n*(S^n:ℕ)=1:=by
  unfold rwScale
  push_cast
  have h:0<(S:ℝ):=by exact_mod_cast (show 0<S from hS)
  exact inv_mul_cancel₀ (pow_pos h _).ne'

theorem rwScale_level_le_one {S:ℕ}(hS:1≤S){n k:ℕ}(hk:k≤n):
    ((S^k:ℕ):ℝ)*rwScale S n≤1:=by
  have h:0<(S:ℝ):=by exact_mod_cast (show 0<S from hS)
  have hSn:0<(S:ℝ)^n:=pow_pos h _
  unfold rwScale
  push_cast
  rw [←div_eq_mul_inv,div_le_one hSn]
  exact pow_le_pow_right₀ (by exact_mod_cast hS) hk

/-- Ren–Wang Proposition 4.4 in the actual grid-ball-covering
form of Definitions 1.3, 2.1–2.3 and 3.1–3.3, with explicit polynomial
logarithmic losses for fixed n. The obtained bound is stronger than
the displayed original with w^(1−ε): it has w itself. All integer
scale factors S≥1 are included, in particular the dyadic case. The
fixed degree-comparability factor B explicitly records the original
|T(p)|≈M condition; it is not a restriction to exact equal degrees. -/
theorem rw_actual_prop44_closed:
    ∃K:ℝ,1≤K∧∀S n:ℕ,1≤S→∀s t C:ℝ,0 ≤ s→s≤1→0 ≤ t→t≤2→1≤C→2 ≤ s+t→
    ∀P:Finset (ℤ×ℤ),P.Nonempty→∀R:Finset ((ℤ×ℤ)×(ℤ×ℤ)),∀M B:ℕ,0<M→1≤B→
      let δ:=rwScale S n
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀x∈R,x.1∈P∧rwIncident δ x.1 x.2)→
      (∀t'∈R.image Prod.snd,-1≤δ*t'.1∧δ*((t'.1:ℝ)+1)≤1)→
      (∀p∈P,M≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤B*M)→
      rwBallDensity P δ t C→(∀p∈P,rwBallDensity (rwTubeRow R p) δ s C)→
      ∃P'⊆P,∃R'⊆R,R'.Nonempty∧
        (∀x∈R',x.1∈P')∧
        P.card≤(rwRefinementLoss R.card)^(2*n)*P'.card∧
        R.card≤B*(rwRefinementLoss R.card)^(2*n)*R'.card∧
        ∀k≤n,∀t'∈R'.image Prod.snd,∀ε:ℝ,0≤ε→
          (rwTubePointCount (P'.image (rwParent (S^k))) ((S^k:ℕ)*δ) (rwParent (S^k) t'):ℝ)≤
            K^(n+1)*(4*C*B)^2*S*(rwLogFactor S n)^(6*n+2)*
              (((S^k:ℕ):ℝ)*δ)^(1-ε)*(P'.image (rwParent (S^k))).card:=by
  obtain ⟨A,D,hA,hD,H⟩:=rw_actual_multiscale_richness
  let K:=A+D+1
  have hK:1≤K:=by dsimp[K];linarith
  refine ⟨K,hK,?_⟩
  intro S n hS s t C hs0 hs1 ht0 ht2 hC hst P hPne R M B hM hB δ hPu hInc hSlope hDegree hPG hTG
  have hδ:0<δ:=rwScale_pos (Nat.zero_lt_of_lt hS) n
  have hN:δ*(S^n:ℕ)=1:=rwScale_total_width hS n
  obtain ⟨F,hFP,hFR,hFM,hLoss₀⟩:=rwBallNice_to_exact hδ hs0 (hs1.trans (by norm_num)) ht0 ht2 hC
    P hPne R M B hM hB hPu hInc hSlope hDegree hPG hTG
  let L:=rwRefinementLoss R.card
  have hL:1≤L:=(by omega : 1≤Nat.log 2 R.card+1).trans (rwRefinementLoss_ge_log _)
  have hLF:rwRefinementLoss F.R.card≤L:=rwRefinementLoss_mono (Finset.card_le_card hFR)
  have hCB:1≤4*C*(B:ℝ):=one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC) (by exact_mod_cast hB)
  obtain ⟨E⟩:=H n S hS s t (4*C*B) hCB hst L hL F hLF
  have hPoint: P.card≤L^(2*n)*E.P.card:=by
    rw [←hFP]
    exact rwPoint_subset_lower F E.P E.R _ E.P_sub E.R_sub E.point E.loss
  have hLoss:R.card≤B*L^(2*n)*E.R.card:=hLoss₀.trans
    ((Nat.mul_le_mul_left B E.loss).trans_eq (by ring))
  have hNpos:0<S^n:=pow_pos (Nat.zero_lt_of_lt hS) _
  have hCard:=rwPhysical_relation_card_bound hδ hN P R hPu hInc hSlope
  have hLlog:(L:ℝ)≤rwLogFactor S n:=rwRefinementLoss_log_bound hNpos hCard
  have hFBound:rwRichConst A D (L:ℝ) (4*C*B) S n≤K^(n+1)*(4*C*B)^2*S*(rwLogFactor S n)^(6*n+2):=by
    unfold rwRichConst
    have H₁:=rwRichFactor_poly hA.le hD.le (show 1≤(L:ℝ) by exact_mod_cast hL) (show A+D+1≤K from le_rfl) n
    refine (mul_le_mul_of_nonneg_left H₁ (by positivity)).trans ?_
    calc
      _≤(4*C*B)^2*S*(K^(n+1)*(rwLogFactor S n)^(6*n+2)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hLlog _) (by positivity)) (by positivity)
      _=_:=by ring
  refine ⟨E.P,hFP ▸ E.P_sub,E.R,E.R_sub.trans hFR,E.R_nonempty,E.point,hPoint,hLoss,?_⟩
  intro k hk t' ht' ε hε
  have hBound:=E.richness k hk t' ht'
  have hWidth:0<((S^k:ℕ):ℝ)*δ:=mul_pos (by exact_mod_cast pow_pos (Nat.zero_lt_of_lt hS) k) hδ
  have hWidth₁:((S^k:ℕ):ℝ)*δ≤1:=rwScale_level_le_one hS hk
  have hPow:((S^k:ℕ):ℝ)*δ≤(((S^k:ℕ):ℝ)*δ)^(1-ε):=by
    conv_lhs => rw [←Real.rpow_one (((S^k:ℕ):ℝ)*δ)]
    exact Real.rpow_le_rpow_of_exponent_ge hWidth hWidth₁ (by linarith)
  have hConstant:0≤K^(n+1)*(4*C*B)^2*S*(rwLogFactor S n)^(6*n+2):=
    (by
      have hLg:0≤rwLogFactor S n:=(Nat.cast_nonneg L).trans hLlog
      positivity)
  exact hBound.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hFBound hPow hWidth.le hConstant)
    (Nat.cast_nonneg _)))

end
end R532
