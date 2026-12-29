module
public import R532.ActualRWMultiSemiPhysical

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

def rwMultiPhysicalCast {d d' s K:ℝ}(h:d=d')(E:R532.RWNiceData d s 0 K):R532.RWNiceData d' s 0 K :=
  h ▸ E
theorem rwMultiPhysicalCast_P {d d' s K:ℝ}(h:d=d')(E:R532.RWNiceData d s 0 K):
    (rwMultiPhysicalCast h E).P=E.P:=by subst d';rfl
theorem rwMultiPhysicalCast_R {d d' s K:ℝ}(h:d=d')(E:R532.RWNiceData d s 0 K):
    (rwMultiPhysicalCast h E).R=E.R:=by subst d';rfl
theorem rwMultiPhysicalCast_M {d d' s K:ℝ}(h:d=d')(E:R532.RWNiceData d s 0 K):
    (rwMultiPhysicalCast h E).M=E.M:=by subst d';rfl

/-- Flexible actual semiwells-spaced block: the reference point
cardinality may lose a small power under physical multi-scale
selection. This avoids assuming exact point mass after refinement. -/
theorem rw_actual_multiscale_semiblock (e J:ℕ) (he:32 ≤ e):
    let η:ℝ:=1/(e:ℝ)
    ∃c:ℝ,0 < c ∧ ∃N₀:ℕ,∀N ≥ N₀,∀s t A C:ℝ,
      0 ≤ s → s ≤ 1 → s ≤ t → t ≤ 2-s → 1 ≤ A → A ≤ (delta N)^(-η^2) → C+2 ≤ J → 
      ∀M:ℕ,0 < M → ∀D:NiceConfig N s A C M,
      (delta N)^(η^2-t) ≤ (D.P.card:ℝ) → (D.P.card:ℝ) ≤ (delta N)^(-t) → 
      (∀j ≤ N,∀q:GridPoint,((D.P.filter (fun p=>R532.rwParent (2^(N-j)) p=q)).card:ℝ) ≤ 
        (delta N)^(-η^2)*max ((R532.rwScale 2 j)^(2-s)*D.P.card) ((R532.rwScale 2 j/delta N)^s)) → 
      c*(delta N)^(-(s+t)/2+9*η+3*η^2/2) ≤ (D.U.card:ℝ)/M:=by
  dsimp only
  let η:ℝ:=1/(e:ℝ)
  have he0:0 < e:=by omega
  have hη:0 < η:=by positivity
  let L:ℝ:=rwMultiCorrectionLoss J
  have hL:1 ≤ L:=by dsimp[L];exact_mod_cast (show 1 ≤ rwMultiCorrectionLoss J by unfold rwMultiCorrectionLoss;omega)
  let C₀:ℝ:=400+8*L
  have hC₀:1 ≤ C₀:=by dsimp[C₀];linarith
  have hC₀p:0 < C₀:=by linarith
  obtain ⟨c,hc,N₀,H⟩:=R532.rw_actual_prop46_dyadic e he hC₀ hC₀
  refine ⟨c/(C₀*L^2),by positivity,N₀,?_⟩
  intro N hn s t A C hs hs1 hst ht hA hAW hC M hM D hLo hUp hSemi
  let δ:=delta N
  let W:=δ^(-η^2)
  let K:=C₀*W
  have hd:0 < δ:=delta_pos N
  have hd1:δ ≤ 1:=delta_le_one N
  have hW:1 ≤ W:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by nlinarith [sq_nonneg η])
  have hK:1 ≤ K:=one_le_mul_of_one_le_of_one_le hC₀ hW
  have hKr:δ=R532.rwScale 2 N:=rwMulti_delta_rw N
  obtain ⟨m,hm,R,hMloss,hR,hInc,hSlope,hDeg,hBall⟩:=rwMultiCorrected_configuration hs hs1 (zero_le_one.trans hA) hC hM D
  let P:=D.P.image rwMultiSwap
  have hP:P.Nonempty:=D.P_pos.image _
  have hPcard:P.card=D.P.card:=Finset.card_image_of_injective _ rwMultiSwap_inj
  have hBox:∀p∈P,R532.rwCell δ p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact rwMulti_box_cell (rwMulti_swap_box (D.P_box q hq))
  let W₀:=2*L*W
  have hW₀:1 ≤ W₀:=one_le_mul_of_one_le_of_one_le (by nlinarith) hW
  have hBnd:2*A*L ≤ W₀:=by
    dsimp [W₀];change A ≤ W at hAW
    nlinarith [mul_le_mul_of_nonneg_right hAW (show 0 ≤ 2*L by linarith)]
  have hTG:∀p∈P,R532.rwBallDensity (R532.rwTubeRow R p) δ s W₀:=by
    intro p hp z r hr hr1
    exact (hBall p hp z r hr hr1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBnd (Real.rpow_nonneg (hd.le.trans hr) _)) (Nat.cast_nonneg _))
  let D₀:=rwMultiPhysicalExact hd hs hs1 hW₀ P hP R m hm hBox hInc hSlope hDeg hTG
  have h4W:4*W₀ ≤ K:=by dsimp [W₀,K,C₀];nlinarith
  let E:=R532.rwNice_mono D₀ hd h4W
  have hEPe:E.P=P:=rfl
  have hER:E.R=R:=rfl
  have hEM:E.M=m:=rfl
  have hSemP:∀j ≤ N,∀q:GridPoint,((P.filter (fun p=>R532.rwParent (2^(N-j)) p=q)).card:ℝ) ≤ 
      W*max ((R532.rwScale 2 j)^(2-s)*P.card) ((R532.rwScale 2 j/R532.rwScale 2 N)^s):=by
    intro j hj q
    rw [rwMultiSwap_parent_card,hPcard,←hKr]
    exact hSemi j hj (rwMultiSwap q)
  have hUpP:(P.card:ℝ) ≤ (R532.rwScale 2 N)^(-t):=by rwa [hPcard,←hKr]
  have hMaxBall:=R532.rwActual_max_ball N hs hs1 (zero_le_one.trans hW) P hSemP
  obtain ⟨j,hj,hLarge,hLocal⟩:=R532.rwActual_max_split N hs hs1 ht
    (by norm_num : (1:ℝ) ≤ 1) (show 1 ≤ 100*W by linarith) P (by simpa using hUpP) hMaxBall
  have hKlarge:4*1*(100*W) ≤ K:=by dsimp[K,C₀];nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ W by linarith)]
  have hLarge':R532.rwLargeBallGrowth E.P (R532.rwScale 2 N) (R532.rwScale 2 j) (2-s) K:=by
    rw [hEPe]
    intro z r hr hr1
    exact (hLarge z r hr hr1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKlarge (Real.rpow_nonneg ((R532.rwScale_pos (by norm_num) j).le.trans hr) _)) (Nat.cast_nonneg _))
  have hLocal':R532.rwLocalKatzTaoCount E.P (R532.rwScale 2 N) (R532.rwScale 2 j) s K:=by
    rw [hEPe]
    intro z r hr hr1
    exact (hLocal z r hr hr1).trans (mul_le_mul_of_nonneg_right hKlarge (Real.rpow_nonneg (div_nonneg ((R532.rwScale_pos (by norm_num) N).le.trans hr) (R532.rwScale_pos (by norm_num) N).le) _))
  have hTG':∀p∈E.P,R532.rwBallDensity (R532.rwTubeRow E.R p) (R532.rwScale 2 N) s K:=by
    rw [hEPe,hER,←hKr]
    intro p hp z r hr hr1
    have h:W₀ ≤ K:=by linarith
    exact (hTG p hp z r hr hr1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hd.le.trans hr) _)) (Nat.cast_nonneg _))
  have hKE:K ≤ C₀*(R532.rwScale 2 N)^(-η^2):=by rw [←hKr]
  let E':R532.RWNiceData (R532.rwScale 2 N) s 0 K:=rwMultiPhysicalCast hKr E
  have hE'P:E'.P=P:=(rwMultiPhysicalCast_P hKr E).trans hEPe
  have hE'R:E'.R=R:=(rwMultiPhysicalCast_R hKr E).trans hER
  have hE'M:E'.M=m:=(rwMultiPhysicalCast_M hKr E).trans hEM
  have hh:=H N hn j hj s K K hs hs1 hK hK hKE hKE E'
    (by rwa [hE'P,←hEPe]) (by rwa [hE'P,←hEPe])
    (by rwa [hE'P,hE'R,←hEPe,←hER])
  rw [hE'P,hE'R,hE'M,←hKr,hPcard] at hh
  have hRowMass:1 ≤ K*δ^s*m:=by rw [←hEM];exact (R532.rwNice_mass_lower E hd hd1).2
  have hmLower:=R532.rwCor47_rowmass hd (zero_le_one.trans hK) (Nat.cast_nonneg m) hC₀p
    (show K ≤ C₀*δ^(-η^2) from le_rfl) hRowMass
  have hPoint:(1/W)*δ^(-t) ≤ (D.P.card:ℝ):=by
    have h:1/W=δ^(η^2):=by dsimp[W];rw [Real.rpow_neg hd.le,one_div,inv_inv]
    rw [h,←Real.rpow_add hd,show η^2 + -t=η^2-t by ring]
    exact hLo
  let cmin:ℝ:=(1/W)*(1/C₀)
  have hWinv:1/W ≤ 1:=(div_le_iff₀ (zero_lt_one.trans_le hW)).2 (by simpa using hW)
  have hCinv:1/C₀ ≤ 1:=(div_le_iff₀ hC₀p).2 (by simpa using hC₀)
  have hcmin:0 ≤ cmin:=by positivity
  have hcmin1:cmin ≤ 1/W:=by dsimp[cmin];simpa using mul_le_mul_of_nonneg_left hCinv (by positivity : 0 ≤ 1/W)
  have hcmin2:cmin ≤ Real.sqrt (1/W)*Real.sqrt (1/C₀):=by
    exact mul_le_mul (Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_right hWinv (by positivity : 0 ≤ 1/W)]))
      (Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_right hCinv (by positivity : 0 ≤ 1/C₀)])) (by positivity) (Real.sqrt_nonneg _)
  have hMin:=R532.rwCor47_minimum hd hd1 hs hst ht hW hC₀ (Nat.cast_nonneg D.P.card) (Nat.cast_nonneg m) hcmin hcmin1 hcmin2
    (hcmin1.trans hWinv) hPoint hmLower
  have hTotal:= (mul_le_mul_of_nonneg_left hMin (by positivity : 0 ≤ c*δ^(9*η))).trans hh
  have hEq:c*δ^(9*η)*(cmin*δ^(-(s+t)/2+η^2/2)*(m:ℝ))=
      (c/C₀)*δ^(-(s+t)/2+9*η+3*η^2/2)*(m:ℝ):=by
    have h:1/W=δ^(η^2):=by dsimp[W];rw [Real.rpow_neg hd.le,one_div,inv_inv]
    dsimp [cmin];rw [h]
    have hPow:δ^(9*η)*δ^(η^2)*δ^(-(s+t)/2+η^2/2)=δ^(-(s+t)/2+9*η+3*η^2/2):=by
      rw [←Real.rpow_add hd,←Real.rpow_add hd]
      congr 1 <;> ring
    rw [←hPow]
    ring
  rw [hEq] at hTotal
  have hRatio:=hTotal.trans hR
  have hM' :(M:ℝ) ≤ L*m:=by dsimp[L];exact_mod_cast hMloss
  have hmP:0<(m:ℝ):=by exact_mod_cast hm
  have hMp:0<(M:ℝ):=by exact_mod_cast hM
  apply (le_div_iff₀ hMp).2
  have hCoef:0 ≤ (c/(C₀*L^2))*δ^(-(s+t)/2+9*η+3*η^2/2):=by positivity
  calc
    _ ≤ (c/(C₀*L^2))*δ^(-(s+t)/2+9*η+3*η^2/2)*(L*m):=mul_le_mul_of_nonneg_left hM' hCoef
    _ = ((c/C₀)*δ^(-(s+t)/2+9*η+3*η^2/2)*m)/L:=by field_simp
    _ ≤ (L*D.U.card)/L:=div_le_div_of_nonneg_right hRatio (by positivity)
    _ = _:=by field_simp

end
end R532.OS29
