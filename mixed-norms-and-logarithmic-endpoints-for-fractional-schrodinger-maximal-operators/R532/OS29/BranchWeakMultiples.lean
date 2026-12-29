module
public import R532.OS29.BranchMultiple

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- The growth gain and the even block width are independent of the
fixed incidence tolerance. The lower scale threshold may depend on
that tolerance. -/
theorem actual_nice_weak_ratio_multiples {s t:ℝ}(hs:0 < s)(hs1:s < 1)(hst:s < t)(ht2:t ≤ 2):
    ∃v:ℕ,0 < v∧∃ell g:ℝ,0 < ell∧0 < g∧
      ∀C:ℝ,1 ≤ C→∃m₀:ℕ,∀m ≥ m₀,∀M:ℕ,0 < M→
      ∀D:NiceConfig (2*v*m) s ((delta (2*v*m))^(-ell)) C M,
      pointNC (delta (2*v*m)) t ((delta (2*v*m))^(-ell)) D.P→
      (delta (2*v*m))^(-s-g/2) < (D.U.card:ℝ)/M:=by
  obtain ⟨α,hα,hα1,hReg⟩:=actual_regular_uniform_all_C hs hs1
    (show s < (3*s+t)/4 by linarith) (show (3*s+t)/4 ≤ 2 by linarith)
  let ε:=min (s/4) (min (α/8) (α*(t-s)/512))
  have hε:0 < ε:=lt_min (by positivity) (lt_min (by positivity) (div_pos (mul_pos hα (sub_pos.mpr hst)) (by norm_num)))
  have hεs:ε ≤ s:=le_trans (min_le_left _ _) (by linarith)
  have hεα:ε ≤ α/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hεg:ε ≤ α*(t-s)/512:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨τ,ζ,hτ,hτ1,hζ,hUniform⟩:=actual_branch_uniform_approx hs.le (by linarith) (show 0 < ε/4 by positivity)
  obtain ⟨l,hl⟩:=exists_nat_gt (2/τ+1)
  let ρ:=min (ζ/4) ((t-s)/8)
  have hρ:0 < ρ:=lt_min (by positivity) (div_pos (sub_pos.mpr hst) (by norm_num))
  have hρζ:2*ρ ≤ ζ:=by have h:min (ζ/4) ((t-s)/8) ≤ ζ/4:=min_le_left _ _; dsimp [ρ];linarith
  have hρt:2*ρ ≤ (t-s)/2:=by have h:min (ζ/4) ((t-s)/8) ≤ (t-s)/8:=min_le_right _ _;dsimp [ρ];linarith
  obtain ⟨v₀,hv₀⟩:=dyadic_poly_eventual hρ 4 (by norm_num) 1
  let v:=v₀+1
  have hv:0 < v:=by dsimp [v];omega
  have hWeight:(2*(2*(2*v)+1):ℕ) ≤ (delta (2*v))^(-ρ):=by
    have hh:=hv₀ (2*v) (by dsimp [v];omega)
    push_cast
    simp only [pow_one] at hh
    push_cast at hh
    linarith only [hh]
  let g:=α*(t-s)/128
  have hg:0 < g:=div_pos (mul_pos hα (sub_pos.mpr hst)) (by norm_num)
  let E:=branchFixedLoss l
  let ell:=min ρ (min 1 (min (α*τ/(16*(E+1))) (g/(4*(((E+7)*l:ℕ)+1)))))
  have hEll:0 < ell:=by dsimp [ell]; exact lt_min hρ (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  have hEllρ:ell ≤ ρ:=min_le_left _ _
  have hEll1:ell ≤ 1:=(min_le_right _ _).trans (min_le_left _ _)
  have hEllE:ell*(E:ℝ) ≤ α*τ/16:=by
    have h:ell ≤ α*τ/(16*(E+1)):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh:ell*(16*(E+1)) ≤ α*τ:=(le_div_iff₀ (by positivity)).mp h
    nlinarith only [hh,hEll]
  have hEllg:ell*((E+7)*l:ℕ) ≤ g/4:=by
    have h:ell ≤ g/(4*(((E+7)*l:ℕ)+1)):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh:ell*(4*(((E+7)*l:ℕ)+1)) ≤ g:=(le_div_iff₀ (by positivity)).mp h
    push_cast at hh ⊢
    nlinarith only [hh,hEll]
  refine ⟨v,hv,ell,g,hEll,hg,?_⟩
  intro C hC
  obtain ⟨Nreg,hReg'⟩:=hReg (C+4*l) (by linarith [Nat.cast_nonneg (α:=ℝ) l])
  let Cpoly:=25*((2:ℝ)^(2*v))^2+8*(C+4*l)+3*(2*C+1)+12
  have hCp:0 ≤ Cpoly:=by dsimp [Cpoly]; positivity
  obtain ⟨Npoly,hNpoly⟩:=dyadic_poly_eventual hEll Cpoly hCp 1
  have hτE:0 < ε*τ:=mul_pos hε hτ
  obtain ⟨m₀,hm₀⟩:=exists_nat_gt
    (1+Npoly+4/τ+32/(ε*τ)+8/(3*ε*τ)+64/((t-s)*τ)+2*Nreg/τ)
  refine ⟨m₀,?_⟩
  intro m hm M hM D hNC
  have hmr:(m₀:ℝ) ≤ m:=by exact_mod_cast hm
  have hB:=hm₀.le.trans hmr
  have hA1:0 ≤ 4/τ:=by positivity
  have hA2:0 ≤ 32/(ε*τ):=by positivity
  have hA3:0 ≤ 8/(3*ε*τ):=by positivity
  have hA4:0 ≤ 64/((t-s)*τ):=div_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hst.le) hτ.le)
  have hA5:0 ≤ 2*(Nreg:ℝ)/τ:=by positivity
  have hNpolyM:Npoly ≤ m:=by exact_mod_cast (show (Npoly:ℝ) ≤ m by linarith [Nat.cast_nonneg (α:=ℝ) Npoly])
  have hmR:0 < (m:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) Npoly]
  have hm':0 < m:=by exact_mod_cast hmR
  have hs1':4/(m:ℝ) ≤ τ:=by
    have h:4/τ ≤ (m:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) Npoly]
    have hh:4 ≤ m*τ:=(div_le_iff₀ hτ).mp h
    exact (div_le_iff₀ hmR).mpr (by nlinarith)
  have hs2':32/(m:ℝ) ≤ ε*τ:=by
    have h:32/(ε*τ) ≤ (m:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) Npoly]
    have hh:32 ≤ m*(ε*τ):=(div_le_iff₀ hτE).mp h
    exact (div_le_iff₀ hmR).mpr (by nlinarith)
  have hs3':2/((m:ℝ)*τ) ≤ 3*ε/4:=by
    have h:8/(3*ε*τ) ≤ (m:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) Npoly]
    have hh:8 ≤ m*(3*ε*τ):=(div_le_iff₀ (by positivity)).mp h
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hs4':2/((m:ℝ)*τ) ≤ (t-s)/32:=by
    have h:64/((t-s)*τ) ≤ (m:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) Npoly]
    have hh:64 ≤ m*((t-s)*τ):=(div_le_iff₀ (mul_pos (sub_pos.mpr hst) hτ)).mp h
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hNregM:(Nreg:ℝ) ≤ v*(τ/2*m):=by
    have h:2*(Nreg:ℝ)/τ ≤ (m:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) Npoly]
    have hh:2*(Nreg:ℝ) ≤ m*τ:=(div_le_iff₀ hτ).mp h
    have hv1:1 ≤ (v:ℝ):=by exact_mod_cast hv
    have hvBound:=le_mul_of_one_le_left (show 0 ≤ τ/2*m by positivity) hv1
    linarith
  have hnP:Npoly ≤ 2*v*m:=hNpolyM.trans (by nlinarith)
  have hP:=hNpoly (2*v*m) hnP
  simp only [pow_one] at hP
  have hP':max (25*((2:ℝ)^(2*v))^2) (max (8*(C+4*l)) (max (3*(2*C+1)) (12*(2*v*m:ℕ)+1))) ≤
      (delta (2*v*m))^(-ell):=by
    apply le_trans _ hP
    have hn:0 ≤ (2*v*m:ℕ):=by positivity
    have hN:0 ≤ ((2*v*m:ℕ):ℝ):=by positivity
    have h1:0 ≤ 25*((2:ℝ)^(2*v))^2:=by positivity
    have h2:0 ≤ 8*(C+4*l):=by positivity
    have h3:0 ≤ 3*(2*C+1):=by positivity
    have hCp':12 ≤ Cpoly:=by dsimp [Cpoly]; linarith
    have h4:0 ≤ Cpoly*((2*v*m:ℕ)+3):=by positivity
    apply max_le
    · have h0:25*((2:ℝ)^(2*v))^2 ≤ Cpoly:=by dsimp [Cpoly];linarith
      exact h0.trans (le_mul_of_one_le_right hCp (by linarith))
    · apply max_le
      · have h0:8*(C+4*l) ≤ Cpoly:=by dsimp [Cpoly];linarith
        exact h0.trans (le_mul_of_one_le_right hCp (by linarith))
      · apply max_le
        · have h0:3*(2*C+1) ≤ Cpoly:=by dsimp [Cpoly];linarith
          exact h0.trans (le_mul_of_one_le_right hCp (by linarith))
        · have h0:=mul_le_mul_of_nonneg_right hCp' (show 0 ≤ ((2*v*m:ℕ):ℝ)+3 by positivity)
          linarith
  exact branch_actual_multiple_fixed hs hs1 hst ht2 hα hα1 hε hεs hεg hεα hτ hτ1 hζ hρ hEll hEllρ hEll1 hρζ hρt hEllE hg le_rfl hEllg hv hm' hC hl.le hUniform hReg' hWeight hs1' hs2' hs3' hs4' hNregM hP' hM D hNC

end
end R532.OS29
