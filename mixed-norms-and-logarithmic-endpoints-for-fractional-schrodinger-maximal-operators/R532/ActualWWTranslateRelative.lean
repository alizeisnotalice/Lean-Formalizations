module
public import R532.ActualWWTranslateDyadic
public import R532.ActualRWUniformAD

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem wwGridBlock_unit_cell {N:ℕ}{p:ℤ×ℤ}(hp:p∈wwGridBlock (2^N) 0):
    rwCell (delta N) p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1:=by
  have hd:=delta_pos N
  have he:=delta_mul_base N
  change delta N * ((2:ℕ)^N:ℕ) = 1 at he
  simp only [wwGridBlock,Finset.mem_product,Finset.mem_Ico,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add,mul_one] at hp
  intro x hx
  have hx1:(0:ℝ)≤p.1:=by exact_mod_cast hp.1.1
  have hx2:(p.1:ℝ)+1≤((2:ℕ)^N:ℕ):=by exact_mod_cast (show p.1+1≤((2:ℕ)^N:ℕ) by omega)
  have hy1:(0:ℝ)≤p.2:=by exact_mod_cast hp.2.1
  have hy2:(p.2:ℝ)+1≤((2:ℕ)^N:ℕ):=by exact_mod_cast (show p.2+1≤((2:ℕ)^N:ℕ) by omega)
  exact ⟨⟨(mul_nonneg hd.le hx1).trans hx.1.1,hx.1.2.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hx2 hd.le])⟩,
    ⟨(mul_nonneg hd.le hy1).trans hx.2.1,hx.2.2.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hy2 hd.le])⟩⟩

/-- Geometric filling yields the genuine relative ball density at one
finer dyadic scale. This is the actual P enlarged by translated copies;
no additional line-set regularity is assumed. -/
theorem ww_actual_relative_translate_fill (n:ℕ){t K:ℝ}(ht:0≤t)(ht2:t≤2)(hK:0≤K)
    (P:Finset (ℤ×ℤ))(hP:P.Nonempty)(hBox:P⊆wwGridBlock (2^n) 0)
    (hKT:∀j≤n,∀q:ℤ×ℤ,((P∩wwGridBlock (2^(n-j)) q).card:ℝ)≤
      K*((((2:ℕ)^(n-j):ℕ):ℝ)^t)):
    ∃A⊆wwGridBlock (2^n) 0,∃U:Finset (ℤ×ℤ),
      (A.card:ℝ)≤((2:ℝ)^n)^t/(4*(P.card:ℝ))+1 ∧
      U⊆A.biUnion (fun q=>wwShift q P) ∧ U.Nonempty ∧
      (∀p∈U,rwCell (delta (n+1)) p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1)∧
      ((2:ℝ)^n)^t/8 ≤ U.card ∧
      rwBallDensity U (delta (n+1)) t (3200*((n:ℝ)+1+4*K)):=by
  obtain ⟨A,hAS,U,hAC,hAU,hUB,hUM,hUG⟩:=ww_actual_dyadic_translate_fill n ht ht2 hK P hP hBox hKT
  let L:ℝ:=(2:ℝ)^n
  let C:ℝ:=32*((n:ℝ)+1+4*K)
  have hL:0 < L:=by dsimp[L];positivity
  have hM:L^t/8≤U.card:=by simpa only [L,Nat.cast_pow,Nat.cast_ofNat] using hUM
  have hUC:U.Nonempty:=Finset.card_pos.mp (by
    have H:0 < (U.card:ℝ):=(div_pos (Real.rpow_pos_of_pos hL _) (by norm_num)).trans_le hM
    exact_mod_cast H)
  have hC:1≤C:=by dsimp[C];nlinarith [hK,Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨A,hAS,U,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hAC,hAU,hUC,?_,hM,?_⟩
  · intro p hp
    apply wwGridBlock_unit_cell (N:=n+1)
    rw [pow_succ']
    exact hUB hp
  · rw [←rwMulti_rwScale_delta]
    have hParent:∀j≤n+1,∀q:ℤ×ℤ,
      ((U.filter (fun p=>rwParent (2^(n+1-j)) p=q)).card:ℝ)≤C*(rwScale 2 j)^t*U.card:=by
      intro j hj q
      by_cases h0:j=0
      · subst j
        have hle:((U.filter (fun p=>rwParent (2^(n+1-0)) p=q)).card:ℝ)≤U.card:=by exact_mod_cast Finset.card_filter_le _ _
        rw [show rwScale 2 0=1 by simp [rwScale],Real.one_rpow,mul_one]
        exact hle.trans (by simpa using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α:=ℝ) U.card))
      · have hJ:j-1≤n:=by omega
        have he:n-(j-1)=n+1-j:=by omega
        have H:=hUG (j-1) hJ q
        rw [he] at H
        have hW:(((2:ℕ)^(n+1-j):ℕ):ℝ)=(2*L)*rwScale 2 j:=by
          have h:=rwScale_two_coarse_factor hj
          have hn:rwScale 2 (n+1)=(2*L)⁻¹:=by simp only [rwScale,L,Nat.cast_ofNat,pow_succ']
          rw [hn] at h
          have h2:0 < 2*L:=by positivity
          apply (mul_right_cancel₀ (inv_ne_zero h2.ne') ?_)
          rw [h]; field_simp [h2.ne']
        have hTwo:(2:ℝ)^t≤4:=(Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ht2).trans_eq (by norm_num [Real.rpow_two])
        have hB: (L:ℝ)^t ≤8*(U.card:ℝ):=by linarith
        have hr:=rwScale_pos (by norm_num : 0 < (2:ℕ)) j
        calc
          _≤_:=H
          _≤C*(rwScale 2 j)^t*U.card:=by
            rw [hW,Real.mul_rpow (by positivity) hr.le,Real.mul_rpow (by norm_num) hL.le]
            have hPow:(2:ℝ)^t*L^t ≤ 4*(8*(U.card:ℝ)):=mul_le_mul hTwo hB (Real.rpow_nonneg hL.le _) (by norm_num)
            calc
              _≤((n:ℝ)+1+4*K)*(4*(8*(U.card:ℝ))*(rwScale 2 j)^t):=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hr.le _)) (by positivity [hK])
              _=_:=by dsimp[C];ring
    have H:=rwADUpper_ball U (n+1) ht ht2 (zero_le_one.trans hC) hParent
    convert H using 1
    dsimp[C];ring

end
end R532.OS29
