module
public import R532.ActualRWCoarseLargeGrowth

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Actual coarse large-scale relative richness on the physical
original parent grid. The only point density assumption is at and
above the separated width. Losses are explicit powers of the actual
incidence refinement log and no unrestricted richness is assumed. -/
theorem rw_actual_coarse_large_refinement:
    ∃A:ℝ,1≤ A∧∀S n V:ℕ,1≤ S→0< V→∀δ s t C:ℝ,0<δ→1≤ C→2≤ s+t→
      (V:ℝ)*δ= rwScale S n→∀D:RWNiceData δ s 0 C,∀L:ℕ,1≤ L→ rwRefinementLoss D.R.card≤ L→
      (∀U:ℕ,0< U→((V:ℝ)*δ)*U≤1→∀q:ℤ×ℤ,
        ((D.P.filter (fun p=> rwParent (V*U) p= q)).card:ℝ)≤ C*(((V:ℝ)*δ)*U)^t*D.P.card)→
      ∃P'⊆D.P,∃R'⊆D.R,R'.Nonempty∧(∀x∈R',x.1∈P')∧ D.R.card≤ L^(2*n+1)*R'.card∧
        ∀k≤ n,∀t'∈R'.image Prod.snd,
          (rwTubePointCount (P'.image (rwParent (V*S^k))) ((S^k:ℕ)*((V:ℝ)*δ)) (rwParent (V*S^k) t'):ℝ)≤
          A^(n+1)*C^2*(S:ℝ)*(L:ℝ)^(6*n+4)*((S^k:ℕ)*((V:ℝ)*δ))*(P'.image (rwParent (V*S^k))).card:= by
  obtain ⟨a,b,ha,hb,H⟩:= rw_actual_multiscale_richness
  let A:= a+b+1
  have hA:1≤ A:= by dsimp[A];linarith
  refine ⟨A,hA,?_⟩
  intro S n V hS hV δ s t C hδ hC hst hΔ D L hL hLoss hPG
  have hC0:0≤ C:= zero_le_one.trans hC
  have hLr:1≤(L:ℝ):= by exact_mod_cast hL
  have hS0:0< S:= Nat.zero_lt_of_lt hS
  obtain ⟨E⟩:= rwCoarseChoice_exists D V
  have hScale:(V:ℝ)*δ*((S^n:ℕ):ℝ)=1:= by rw [hΔ];exact rwScale_total_width hS n
  let D₀:= rwCoarseChoice_large_nice E hδ hV hC0 hScale hPG
  let D₁:= rwNice_change_scale D₀ hΔ
  let Dc:= rwNice_mono D₁ (rwScale_pos hS0 n) (mul_le_mul_of_nonneg_left (show (rwRefinementLoss D.R.card:ℝ)≤ L by exact_mod_cast hLoss) hC0)
  have hLc:rwRefinementLoss Dc.R.card≤ L:=(rwRefinementLoss_mono
    (Finset.card_image_le.trans (Finset.card_le_card E.Rf_sub))).trans hLoss
  have hCL:1≤ C*(L:ℝ):= one_le_mul_of_one_le_of_one_le hC hLr
  obtain ⟨Z⟩:= H n S hS s t (C*(L:ℝ)) hCL hst L hL Dc hLc
  let R':= E.relationLift Z.R
  have hR':R'⊆D.R:= E.relationLift_sub Z.R
  have hLoss':D.R.card≤ L^(2*n+1)*R'.card:= by
    have H₀:= E.lift_loss Z.R Z.R_sub (L^(2*n)) Z.loss
    exact H₀.trans ((Nat.mul_le_mul_right R'.card (Nat.mul_le_mul_right (L^(2*n)) hLoss)).trans_eq
      (by rw [pow_succ,mul_comm L]))
  let P':= E.fineLift Z.P
  refine ⟨P',E.fineLift_sub Z.P,R',hR',E.relationLift_nonempty Z.R Z.R_sub Z.R_nonempty,
    E.relationLift_point Z.P Z.R Z.point,hLoss',?_⟩
  intro k hk t' ht'
  have hT:rwParent V t'∈Z.R.image Prod.snd:= E.relationLift_tube Z.R ht'
  have hRich:= Z.richness k hk (rwParent V t') hT
  have hImage:P'.image (rwParent (V*S^k))= Z.P.image (rwParent (S^k)):= by
    rw [←E.fineLift_image Z.P Z.P_sub,Finset.image_image]
    exact Finset.image_congr (fun p hp=> by rw [Function.comp_apply,rwParent_compose hV (pow_pos hS0 k)])
  rw [hImage,←rwParent_compose hV (pow_pos hS0 k),hΔ]
  have hF:rwRichConst a b (L:ℝ) (C*(L:ℝ)) S n≤ A^(n+1)*C^2*(S:ℝ)*(L:ℝ)^(6*n+4):= by
    unfold rwRichConst
    have HH:= mul_le_mul_of_nonneg_left (rwRichFactor_poly ha.le hb.le hLr (show a+b+1≤ A by rfl) n)
      (show 0≤(C*(L:ℝ))^2*(S:ℝ) by positivity)
    refine HH.trans_eq ?_
    rw [show 6*n+4=6*n+2+2 by omega,pow_add]
    ring
  exact hRich.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hF (mul_nonneg (Nat.cast_nonneg _) (rwScale_pos hS0 n).le)) (Nat.cast_nonneg _))

end
end R532
