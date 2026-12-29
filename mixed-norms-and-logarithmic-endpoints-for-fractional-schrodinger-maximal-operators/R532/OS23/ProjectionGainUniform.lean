module
public import R532.OS23.ProjectionGainNumerics

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7500000

/-- Actual uniform-tree gain, with ε chosen before w and W. The old
loss enters ε, but the gain ζ·ζdir/48 does not depend on it. -/
theorem actual_projection_gain_uniform {s t σ ζ ζdir α β γ χ:ℝ}
    (hs:0 < s)(hs1:s ≤ 1)(ht:0 ≤ t)(ht2:t ≤ 2)(hσ:0 ≤ σ)(hσ1:σ ≤ 1)
    (hζ:0 < ζ)(hζ1:ζ ≤ 1)(hDir:0 < ζdir)(hDirs:ζdir ≤ s)
    (hβ:0 ≤ β)(hβσ:β ≤ σ)(hγ:γ=s-ζdir)(hχ:40*ζ ≤ χ)(hα:t-σ+6*ζ ≤ α)
    (hABC:∃N:ℕ,∀m ≥ N,StrongABCAt m α β γ χ)
    (hPold:ProjectionProperty s t σ):
    ∃ε:ℝ,0 < ε ∧ ∀w:ℕ,0 < w → ∀W:ℝ,1 ≤ W → ∃m₀:ℕ,∀m ≥ m₀,
      ∀P:Finset GridPoint,P.Nonempty → (∀p∈P,inBox (w*m) p) → 
      regularCover (w*m) t ((delta (w*m))^(-ε)) P → 
      ∀D:Finset GridPoint,D.Nonempty → horizontalGrid D → (∀x∈D,inBox (w*m) x) → 
      (∀j ≤ m,branchUniformAt D (w*j)) → 
      lineNC (delta (w*m)) s ((delta (w*m))^(-ε)) (physicalDirections (w*m) D) → 
      ∃x∈D,((projectionHigh (w*m) (gridX (delta (w*m)) x) W ((delta (w*m))^(-σ+ζ*ζdir/48)) P).card:ℝ)
         < (delta (w*m))^(-t+ε):=by
  obtain ⟨e,he,hOld⟩:=hPold
  obtain ⟨NABC,hNABC⟩:=hABC
  let lam:=ζ*ζdir/1000
  let ε:=min (ζdir/24) (min (ζ*ζdir/384) (e*lam/60))
  have hlam:0 < lam:=by dsimp [lam];positivity
  have hε:0 < ε:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεdir:ε ≤ ζdir/24:=min_le_left _ _
  have hεsmall:ε ≤ ζ*ζdir/384:=(min_le_right _ _).trans (min_le_left _ _)
  have hεgap:ε ≤ e*lam/60:=(min_le_right _ _).trans (min_le_right _ _)
  have hDir1:ζdir ≤ 1:=hDirs.trans hs1
  have hZ:0 < ζ*ζdir:=mul_pos hζ hDir
  refine ⟨ε,hε,?_⟩
  intro w hw W hW
  let A:=(2:ℝ)^(w+4)
  let Bdir:=25*((2:ℝ)^w)^2*(2:ℝ)^(3*w)
  let C:=257+81+256+2*A+4*Bdir+1000*(2*(W+7)+3)^2+2*(2*(2*W+3)+1)+2
  have hA:0 ≤ A:=by dsimp [A];positivity
  have hBd:0 ≤ Bdir:=by dsimp [Bdir];positivity
  have hC:0 ≤ C:=by dsimp [C];nlinarith only [hA,hBd,sq_nonneg (2*(W+7)+3),hW]
  have hWold:1 ≤ 2*W+30+A:=by linarith
  obtain ⟨Nold,hNold⟩:=hOld (2*W+30+A) hWold
  obtain ⟨Npoly,hNpoly⟩:=dyadic_poly_eventual hε C hC 2
  let L:=24/ζdir+24*(NABC:ℝ)/ζdir+(Nold:ℝ)/lam+768/(ζ*ζdir)+1
  obtain ⟨J,hJ⟩:=exists_nat_gt L
  refine ⟨max J Npoly,?_⟩
  intro m hm P hP hBox hReg D hD0 hD hDbox hDU hNC
  let n:=w*m
  let l:=⌈lam*(n:ℝ)⌉₊
  let K:=(delta n)^(-ε)
  let H:=(delta n)^(-t+ε)
  let B:=(delta n)^(-t+8*ε)
  let N:=(delta n)^(-σ+ζ*ζdir/48)
  have hn:m ≤ n:=by dsimp [n];simpa using Nat.mul_le_mul_right m (show 1 ≤ w by omega)
  have hnJ:(J:ℝ) ≤ n:=by exact_mod_cast (le_max_left _ _).trans (hm.trans hn)
  have hmJ:(J:ℝ) ≤ m:=by exact_mod_cast (le_max_left _ _).trans hm
  have hLm:L < (m:ℝ):=hJ.trans_le hmJ
  have hLn:L < (n:ℝ):=hJ.trans_le hnJ
  have hL1:0 ≤ 24/ζdir:=div_nonneg (by norm_num) hDir.le
  have hL2:0 ≤ 24*(NABC:ℝ)/ζdir:=div_nonneg (by positivity) hDir.le
  have hL3:0 ≤ (Nold:ℝ)/lam:=div_nonneg (by positivity) hlam.le
  have hL4:0 ≤ 768/(ζ*ζdir):=div_nonneg (by norm_num) hZ.le
  have hm0:0 < m:=by
    have hh:0 < (m:ℝ):=by dsimp [L] at hLm;linarith only [hL1,hL2,hL3,hL4,hLm]
    exact_mod_cast hh
  have hmLarge:1/(m:ℝ) ≤ ζdir/24:=by
    have hh:24/ζdir ≤ (m:ℝ):=by dsimp [L] at hLm;linarith only [hL2,hL3,hL4,hLm]
    have h:= (div_le_iff₀ hDir).mp hh
    apply (div_le_iff₀ (show (0:ℝ) < m by exact_mod_cast hm0)).mpr
    nlinarith only [h]
  have hNABCsize:(NABC:ℝ) ≤ ζdir/24*n:=by
    have hh:24*(NABC:ℝ)/ζdir ≤ (n:ℝ):=by dsimp [L] at hLn;linarith only [hL1,hL3,hL4,hLn]
    nlinarith only [(div_le_iff₀ hDir).mp hh]
  have hlLower:lam*(n:ℝ) ≤ l:=Nat.le_ceil _
  have hlUpper:(l:ℝ) ≤ lam*(n:ℝ)+1:=(Nat.ceil_lt_add_one (mul_nonneg hlam.le (by positivity))).le
  have hLold:Nold ≤ l:=by
    have hh:(Nold:ℝ)/lam ≤ n:=by dsimp [L] at hLn;linarith only [hL1,hL2,hL4,hLn]
    exact_mod_cast (show (Nold:ℝ) ≤ l by nlinarith only [(div_le_iff₀ hlam).mp hh,hlLower])
  have hLarge:2 ≤ ζ*ζdir/384*(n:ℝ):=by
    have hh:768/(ζ*ζdir) ≤ n:=by dsimp [L] at hLn;linarith only [hL1,hL2,hL3,hLn]
    nlinarith only [(div_le_iff₀ hZ).mp hh]
  have hGap:30*ε*(n:ℝ) ≤ e*l:=by
    have h1:=mul_le_mul_of_nonneg_right hεgap (show 0 ≤ (n:ℝ) by positivity)
    have h2:=mul_le_mul_of_nonneg_left hlLower he.le
    nlinarith only [h1,h2,mul_nonneg (show 0 ≤ lam by exact hlam.le) (mul_nonneg he.le (show 0 ≤ (n:ℝ) by positivity))]
  have hPoly:C*((n+1:ℕ):ℝ)^2 ≤ K:=by
    apply le_trans _ (hNpoly n ((le_max_right _ _).trans (hm.trans hn)))
    apply mul_le_mul_of_nonneg_left _ hC
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hCbound:C ≤ K:=by
    have h1:1 ≤ ((n+1:ℕ):ℝ)^2:=one_le_pow₀ (by exact_mod_cast (show 1 ≤ n+1 by omega))
    exact (le_mul_of_one_le_right hC h1).trans hPoly
  have h257:257*((n+1:ℕ):ℝ)^2 ≤ K:=mul_le_mul_of_nonneg_right (by dsimp [C];nlinarith only [hA,hBd,sq_nonneg (2*(W+7)+3),hW]) (sq_nonneg _)|>.trans hPoly
  have h256:256 ≤ K:=(by dsimp [C];nlinarith only [hA,hBd,sq_nonneg (2*(W+7)+3),hW] : (256:ℝ) ≤ C).trans hCbound
  have h81:81 ≤ K:=(by norm_num : (81:ℝ) ≤ 256).trans h256
  have h2:2 ≤ K:=(by norm_num : (2:ℝ) ≤ 256).trans h256
  have h2A:2*A ≤ K:=(by dsimp [C];nlinarith only [hBd,sq_nonneg (2*(W+7)+3),hW] : 2*A ≤ C).trans hCbound
  have h4Bd:4*Bdir ≤ K:=(by dsimp [C];nlinarith only [hA,sq_nonneg (2*(W+7)+3),hW] : 4*Bdir ≤ C).trans hCbound
  have hBigConst:1000*(2*(W+7)+3)^2 ≤ K:=(by dsimp [C];nlinarith only [hA,hBd,hW] : 1000*(2*(W+7)+3)^2 ≤ C).trans hCbound
  have hBadConst:2*(2*(2*W+3)+1) ≤ K:=(by dsimp [C];nlinarith only [hA,hBd,sq_nonneg (2*(W+7)+3)] : 2*(2*(2*W+3)+1) ≤ C).trans hCbound
  have hInd:∀d ≥ l,ProjectionAt (d+4) s t σ e (2*W+30+A):=fun d hd=>hNold (d+4) (by omega)
  have hMean:=actual_projection_sparse_slices (l:=l) hw hs.le hs1 ht ht2 hσ1 he hε (show 0 ≤ 2*W+30 by linarith)
    hGap h256 h2A h257 hInd hBox hReg D hDbox hD hDU hNC
  have hNK:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (by linarith)
  have hPoint:=horizontal_pointNC_of_line hD hNC
  obtain ⟨k,hk,hkUpper,hkm,hkLower,hContact⟩:=actual_direction_contact_profile_strong hw hm0 hs hs1 hDir hDirs
    (show ε ≤ ζdir/12 by linarith) hmLarge hD0 hDbox hDU (Real.rpow_pos_of_pos (delta_pos _) _) (le_rfl : K ≤ K) hPoint
  let u:=w*k
  have huLow:ζdir/24*(n:ℝ) ≤ u:=by
    have h:=mul_le_mul_of_nonneg_left hkLower (show 0 ≤ (w:ℝ) by positivity)
    dsimp [n,u];push_cast; nlinarith only [h]
  have huUp:8*u ≤ 3*n:=by dsimp [u,n];nlinarith only [Nat.mul_le_mul_left w hkUpper]
  have huABC:NABC ≤ u:=by exact_mod_cast hNABCsize.trans huLow
  obtain ⟨hDepth,hlU,hKBudget,hShort,hThreshold,hBadBudget,hRet⟩:=
    projection_gain_numeric (n:=n) (u:=u) (l:=l) (ζ:=ζ) (ζdir:=ζdir) (ε:=ε) (σ:=σ) (t:=t) (W:=W)
      hζ hζ1 hDir hDir1 hε huLow huUp hεsmall hlLower hlUpper hLarge h81 hW hBadConst
  have hMean':∑x∈D,((allLocalHigh n l (gridX (delta n) x) (2*W+30) σ P).card:ℝ) ≤ B/2*D.card:=by
    apply hMean.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (le_div_iff₀ (by norm_num : 0 < (2:ℝ))).mpr
    calc
      _ = 2*(delta n)^(-t+16*ε):=by ring
      _  ≤  K*(delta n)^(-t+16*ε):=mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (delta_pos _).le _)
      _ = (delta n)^(-t+15*ε):=by dsimp [K];rw [←Real.rpow_add (delta_pos _)];congr 1;ring
      _  ≤  _:=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
  by_contra! hFail
  exact actual_projection_gain_assembly (w:=w) (m:=m) (k:=k) (l:=l) (s:=s) (γ:=γ) (ζdir:=ζdir)
    (t:=t) (σ:=σ) (ζ:=ζ) (α:=α) (β:=β) (χ:=χ) (W:=W) (K:=K) (H:=H) (N:=N) (B:=B) (Cdir:=Bdir)
    hk hkm hDepth hlU hσ hσ1 hζ hβ hβσ hγ (by linarith) (by linarith) hW hNK
    (Real.rpow_pos_of_pos (delta_pos _) _) (Real.rpow_pos_of_pos (delta_pos _) _) (Real.rpow_pos_of_pos (delta_pos _) _) hBd
    (hNABC u huABC) hχ hα (hBigConst.trans hKBudget) hKBudget (h4Bd.trans hKBudget) hShort hThreshold hBadBudget hRet
    hP hBox hReg hD0 hD hDbox hDU (by rwa [hγ]) hFail hMean'

end
end R532.OS23
