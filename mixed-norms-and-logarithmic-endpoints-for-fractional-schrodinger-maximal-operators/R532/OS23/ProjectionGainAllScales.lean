module
public import R532.OS23.ProjectionCoarseTransfer

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Extend a genuine gain on block-endpoint scales to every dyadic
scale, losing any prescribed positive fraction of the exponent.
Only actual grid ancestor maps and bounded fibers enter. -/
theorem projectionProperty_from_multiples {s t σ σ':ℝ}(hs:0 ≤ s)(hs1:s ≤ 1)(ht:0 < t)
    (hσ:0 ≤ σ')(hGap:σ < σ')
    (h:∃e:ℝ,0 < e ∧ ∃w:ℕ,0 < w ∧ ∀W:ℝ,1 ≤ W → ∃M:ℕ,∀m ≥ M,ProjectionAt (w*m) s t σ e W):
    ProjectionProperty s t σ':=by
  obtain ⟨e,he,w,hw,h⟩:=h
  let a:=min (e/3) (t/2)
  have ha:0 < a:=lt_min (by positivity) (by positivity)
  have hae:a ≤ e/3:=min_le_left _ _
  have hat:a ≤ t/2:=min_le_right _ _
  have hEa:0 < e-a:=by linarith
  let C:=2*(2:ℝ)^(2*w)*(delta w)^(-a)
  have hC:0 < C:=by dsimp [C];positivity [Real.rpow_pos_of_pos (delta_pos w) (-a)]
  have hDw:1 ≤ (delta w)^(-a):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (by linarith)
  have hC2:(2:ℝ)^(2*w) ≤ C:=by
    dsimp [C]
    have hh:0 ≤ (2:ℝ)^(2*w):=by positivity
    nlinarith only [le_mul_of_one_le_right (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hh) hDw,hh]
  have hC1:(delta w)^(-a) ≤ C:=by
    dsimp [C]
    have hh:1 ≤ (2:ℝ)^(2*w):=one_le_pow₀ (by norm_num)
    nlinarith only [le_mul_of_one_le_left (Real.rpow_nonneg (delta_pos w).le (-a)) (show 1 ≤ 2*(2:ℝ)^(2*w) by linarith),hDw]
  refine ⟨a,ha,?_⟩
  intro W hW
  obtain ⟨M,hM⟩:=h (W+5) (by linarith)
  obtain ⟨N₁,hN₁⟩:=dyadic_poly_eventual hEa C hC.le 0
  obtain ⟨N₂,hN₂⟩:=dyadic_poly_eventual (sub_pos.mpr hGap) ((2:ℝ)^(2*w)) (by positivity) 0
  let B:=max M (max N₁ N₂)
  refine ⟨w*B,?_⟩
  intro n hn P hP hBox hReg E hE hEbox hGrid hNC
  let m:=n/w
  let b:=w*m
  let g:=n-b
  let D:=directionGrid n E
  let Q:=P.image (coarseLabel g)
  let F:=physicalDirections b (D.image (coarseLabel g))
  have hm:B ≤ m:=(Nat.le_div_iff_mul_le hw).mpr (by simpa [mul_comm] using hn)
  have hb:b ≤ n:=by dsimp [b,m];exact Nat.mul_div_le _ _
  have hmb:m ≤ b:=by dsimp [b];simpa using Nat.mul_le_mul_right m (show 1 ≤ w by omega)
  have hg:g ≤ w:=by
    have hRem:=Nat.mod_add_div n w
    have hMod:=Nat.mod_lt n hw
    dsimp [g,b,m];omega
  have hCbudget:C ≤ (delta b)^(-(e-a)):=by
    simpa using hN₁ b ((le_max_left _ _).trans ((le_max_right _ _).trans (hm.trans hmb)))
  have hSigBudget:(2:ℝ)^(2*w) ≤ (delta b)^(-(σ'-σ)):=by
    simpa using hN₂ b ((le_max_right _ _).trans ((le_max_right _ _).trans (hm.trans hmb)))
  have hDpow:(delta n)^(-a) ≤ (delta b)^(-a)*(delta w)^(-a):=by
    have he:delta n=delta b*delta g:=by rw [←delta_add,show b+g=n by dsimp [g];omega]
    rw [he,Real.mul_rpow (delta_pos _).le (delta_pos _).le]
    exact mul_le_mul_of_nonneg_left (delta_neg_mono hg ha.le) (Real.rpow_nonneg (delta_pos _).le _)
  have hPbudget:(delta n)^(-a) ≤ (delta b)^(-e):=by
    calc
      _  ≤  (delta b)^(-a)*(delta w)^(-a):=hDpow
      _  ≤  (delta b)^(-a)*C:=mul_le_mul_of_nonneg_left hC1 (Real.rpow_nonneg (delta_pos _).le _)
      _  ≤  (delta b)^(-a)*(delta b)^(-(e-a)):=mul_le_mul_of_nonneg_left hCbudget (Real.rpow_nonneg (delta_pos _).le _)
      _ = _:=by rw [←Real.rpow_add (delta_pos _)];congr 1;ring
  have hDirBudget:2*(2:ℝ)^(2*g)*(delta n)^(-a) ≤ (delta b)^(-e):=by
    have hMpow:(2:ℝ)^(2*g) ≤ (2:ℝ)^(2*w):=pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _  ≤  2*(2:ℝ)^(2*w)*((delta b)^(-a)*(delta w)^(-a)):=mul_le_mul (mul_le_mul_of_nonneg_left hMpow (by norm_num)) hDpow
        (Real.rpow_nonneg (delta_pos _).le _) (by positivity)
      _ = (delta b)^(-a)*C:=by dsimp [C];ring
      _  ≤  (delta b)^(-a)*(delta b)^(-(e-a)):=mul_le_mul_of_nonneg_left hCbudget (Real.rpow_nonneg (delta_pos _).le _)
      _ = _:=by rw [←Real.rpow_add (delta_pos _)];congr 1;ring
  have hMbudget:(2:ℝ)^(2*g)*(delta b)^(-σ) ≤ (delta n)^(-σ'):=by
    calc
      _  ≤  (2:ℝ)^(2*w)*(delta b)^(-σ):=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (Real.rpow_nonneg (delta_pos _).le _)
      _  ≤  (delta b)^(-(σ'-σ))*(delta b)^(-σ):=mul_le_mul_of_nonneg_right hSigBudget (Real.rpow_nonneg (delta_pos _).le _)
      _ = (delta b)^(-σ'):=by rw [←Real.rpow_add (delta_pos _)];congr 1;ring
      _  ≤  _:=delta_neg_mono hb hσ
  have hQ0:Q.Nonempty:=hP.image _
  have hQbox:∀q∈Q,inBox b q:=by
    intro q hq;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact coarseLabel_box_general b g (by rw [show b+g=n by dsimp [g];omega];exact hBox p hp)
  have hQreg:regularCover b t ((delta b)^(-e)) Q:=by
    apply regular_cover_enlarge hPbudget
    apply regular_cover_coarse
    rwa [show b+g=n by dsimp [g];omega]
  have hD0:D.Nonempty:=hE.image _
  have hDH:horizontalGrid D:=directionGrid_horizontal _ _
  have hDbox:=directionGrid_box (n:=n) hEbox
  have hErec:physicalDirections n D=E:=directionGrid_recover hGrid
  have hF0:F.Nonempty:=(hD0.image _).image _
  have hCbox:∀q∈D.image (coarseLabel g),inBox b q:=by
    intro q hq;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact coarseLabel_box_general b g (by rw [show b+g=n by dsimp [g];omega];exact hDbox p hp)
  have hFbox:=physicalDirections_box hCbox
  have hFgrid:onGrid (delta b) F:=physicalDirections_onGrid le_rfl
  have hFNC:lineNC (delta b) s ((delta b)^(-e)) F:=by
    have hN:=coarse_directionNC_no_uniform hb hs hs1 (Real.rpow_nonneg (delta_pos n).le _) hDH (hErec.symm ▸ hNC)
    intro z r hr
    exact (hN z r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDirBudget (Real.rpow_nonneg ((delta_pos _).le.trans hr) _)) (by positivity))
  obtain ⟨φ,hφ,hSmall⟩:=hM m ((le_max_left _ _).trans hm) Q hQ0 hQbox hQreg F hF0 hFbox hFgrid hFNC
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hφ
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hq
  let θ:=gridX (delta n) x
  let θ':=gridX (delta b) (coarseLabel g x)
  have hθE:θ∈E:=by rw [←hErec];exact Finset.mem_image_of_mem _ hx
  have hθ:|θ| ≤ 1:=by rw [abs_of_nonneg (hEbox θ hθE).1];exact (hEbox θ hθE).2.le
  have hSnap:|θ-θ'| ≤ delta b:=by
    have hOff:=offsets_general b g x
    rw [show b+g=n by dsimp [g];omega] at hOff
    change |gridX (delta n) x-gridX (delta b) (coarseLabel g x)| ≤ _
    rw [abs_of_nonneg hOff.1];exact hOff.2.1.le
  let G:=projectionHigh n θ W ((delta n)^(-σ')) P
  let V:=projectionHigh b θ' (W+5) ((delta b)^(-σ)) Q
  have hSub:G.image (coarseLabel g) ⊆ V:=coarse_projection_high_capture hb hθ hSnap (by linarith) hBox hMbudget
  have hVsmall:(V.card:ℝ) < (delta b)^(-t+e):=hSmall
  have hGsmall:(G.card:ℝ) < (2:ℝ)^(2*g)*(delta b)^(-t+e):=
    (coarse_image_mass_bound g G).trans_lt (mul_lt_mul_of_pos_left ((by exact_mod_cast Finset.card_le_card hSub :
      ((G.image (coarseLabel g)).card:ℝ) ≤ V.card).trans_lt hVsmall) (by positivity))
  refine ⟨θ,hθE,hGsmall.trans_le ?_⟩
  calc
    _  ≤  (2:ℝ)^(2*w)*(delta b)^(-t+e):=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (Real.rpow_nonneg (delta_pos _).le _)
    _  ≤  C*(delta b)^(-t+e):=mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg (delta_pos _).le _)
    _  ≤  (delta b)^(-(e-a))*(delta b)^(-t+e):=mul_le_mul_of_nonneg_right hCbudget (Real.rpow_nonneg (delta_pos _).le _)
    _ = (delta b)^(-t+a):=by rw [←Real.rpow_add (delta_pos _)];congr 1;ring
    _  ≤  _:=by rw [show -t+a=-(t-a) by ring];exact delta_neg_mono hb (show 0 ≤ t-a by linarith)

theorem actual_projection_improvement {s t σ ζ ζdir α β γ χ:ℝ}
    (hs:0 < s)(hs1:s ≤ 1)(ht:0 < t)(ht2:t ≤ 2)(hσ:0 ≤ σ)(hσ1:σ ≤ 1)
    (hζ:0 < ζ)(hζ1:ζ ≤ 1)(hDir:0 < ζdir)(hDirs:ζdir ≤ s)
    (hβ:0 ≤ β)(hβσ:β ≤ σ)(hγ:γ=s-ζdir)(hχ:40*ζ ≤ χ)(hα:t-σ+6*ζ ≤ α)
    (hNonneg:0 ≤ σ-ζ*ζdir/96)
    (hABC:∃N:ℕ,∀m ≥ N,StrongABCAt m α β γ χ)(hOld:ProjectionProperty s t σ):
    ProjectionProperty s t (σ-ζ*ζdir/96):=
  projectionProperty_from_multiples hs.le hs1 ht hNonneg (by nlinarith [mul_pos hζ hDir])
    (actual_projection_gain_multiples hs hs1 ht.le ht2 hσ hσ1 hζ hζ1 hDir hDirs hβ hβσ hγ hχ hα hABC hOld)

end
end R532.OS23
