module
public import R532.ActualWWTranslateGrid

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- Genuine deterministic arithmetic for the finite two-dimensional
scale hierarchy. The target is a fixed fraction of L^t. -/
theorem wwFill_dyadic_budget (n:ℕ){t:ℝ}(ht:0≤t)(ht2:t≤2):
    let L:ℝ:=(2:ℕ)^n
    let T:=L^t/8
    2*T*(1+∑j∈Finset.range (n+1),
      (((2:ℕ)^(n-j):ℕ):ℝ)^2/(((n:ℝ)+1)*((((2:ℕ)^(n-j):ℕ):ℝ)^t)))≤L^2:=by
  intro L T
  have hL:1≤L:=by dsimp[L];exact_mod_cast (one_le_pow₀ (by norm_num : 1≤(2:ℕ)) : 1≤2^n)
  have hL0:0 < L:=zero_lt_one.trans_le hL
  have hSum:∑j∈Finset.range (n+1),
      (((2:ℕ)^(n-j):ℕ):ℝ)^2/(((n:ℝ)+1)*((((2:ℕ)^(n-j):ℕ):ℝ)^t)) ≤ L^(2-t):=by
    calc
      _≤∑j∈Finset.range (n+1),L^(2-t)/((n:ℝ)+1):=by
        apply Finset.sum_le_sum
        intro j hj
        let W:ℝ:=((2:ℕ)^(n-j):ℕ)
        have hW:0 < W:=by positivity
        have hWL:W≤L:=by dsimp [W,L];exact_mod_cast pow_le_pow_right₀ (by norm_num : 1≤(2:ℕ)) (Nat.sub_le n j)
        change W^2/(((n:ℝ)+1)*W^t)≤_
        rw [←Real.rpow_two,show W^(2:ℝ)/(((n:ℝ)+1)*W^t)= (W^(2:ℝ)/W^t)/((n:ℝ)+1) by rw [div_div, mul_comm (W^t)],←Real.rpow_sub hW]
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hW.le hWL (by linarith)) (by positivity)
      _=_:=by simp [nsmul_eq_mul];field_simp
  have hLt:L^t≤L^2:=(Real.rpow_le_rpow_of_exponent_le hL ht2).trans_eq (Real.rpow_two _)
  have hProd:L^t*L^(2-t)=L^2:=by rw [←Real.rpow_add hL0,show t+(2-t)=2 by ring,Real.rpow_two]
  calc
    _≤2*T*(1+L^(2-t)):=by gcongr
    _=(L^t+L^t*L^(2-t))/4:=by dsimp[T];ring
    _≤L^2:=by rw [hProd];nlinarith [sq_nonneg L]

/-- The standard probabilistic filling in WW Lemma 3.7, made completely
deterministic on the finite original integer grid. The actual retained
point labels are contained in the selected translates (and can be
assigned their original rows). No conclusion-sized density premise:
only absolute Katz–Tao parent occupancy for the original P. -/
theorem ww_actual_dyadic_translate_fill (n:ℕ){t K:ℝ}(ht:0≤t)(ht2:t≤2)(hK:0≤K)
    (P:Finset (ℤ×ℤ))(hP:P.Nonempty)(hBox:P⊆wwGridBlock (2^n) 0)
    (hKT:∀j≤n,∀q:ℤ×ℤ,((P∩wwGridBlock (2^(n-j)) q).card:ℝ)≤
       K*((((2:ℕ)^(n-j):ℕ):ℝ)^t)):
    let L:ℕ:=2^n
    ∃A⊆wwGridBlock L 0,∃U:Finset (ℤ×ℤ),
      (A.card:ℝ)≤(L:ℝ)^t/(4*(P.card:ℝ))+1 ∧
      U⊆A.biUnion (fun q=>wwShift q P) ∧ U⊆wwGridBlock (2*L) 0 ∧
      (L:ℝ)^t/8≤U.card ∧
      ∀j≤n,∀q:ℤ×ℤ,((U.filter (fun p=>rwParent (2^(n-j)) p=q)).card:ℝ)≤
        ((n:ℝ)+1+4*K)*((((2:ℕ)^(n-j):ℕ):ℝ)^t):=by
  classical
  intro L
  let S:=wwGridBlock L 0
  let H:=wwGridBlock (2*L) 0
  let I:=Finset.range (n+1)
  let W:=fun j:ℕ=>2^(n-j)
  let B:=fun j=>wwGridBlockFamily (W j) H
  let a:=fun j=>((n:ℝ)+1)*(W j:ℝ)^t
  let b:=fun j=>(W j:ℝ)^2
  let c:=fun j=>4*K*(W j:ℝ)^t
  have hL:0 < L:=by dsimp[L];positivity
  have hW:∀j,0 < W j:=fun _=>by dsimp[W];positivity
  have hS:S.Nonempty:=by
    apply Finset.card_pos.mp
    change 0 < (wwGridBlock L 0).card
    rw [wwGridBlock_card]
    positivity
  have hBlock:∀j∈I,(↑(B j):Set (Finset (ℤ×ℤ))).PairwiseDisjoint id:=fun j hj=>wwGridBlockFamily_disjoint (hW j) H
  have ha:∀j∈I,0 < a j:=by
    intro j hj
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by exact_mod_cast hW j) _)
  have hb:∀j∈I,0≤b j:=fun _ _=>sq_nonneg _
  have hc:∀j∈I,0≤c j:=fun j hj=>mul_nonneg (mul_nonneg (by norm_num) hK) (Real.rpow_nonneg (by positivity) _)
  have hSize:∀j∈I,∀Q∈B j,(Q.card:ℝ)≤b j:=by
    intro j hj Q hQ
    rw [wwGridBlockFamily_card H hQ]
    simp [b]
  have hCopy:∀q∈S,∀j∈I,∀Q∈B j,((wwShift q P∩Q).card:ℝ)≤c j:=by
    intro q hq j hj Q hQ
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hQ
    have hj':j≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hh:=wwGridBlock_shift_count (hW j) P q r
      (mul_nonneg hK (Real.rpow_nonneg (by positivity : 0≤(W j:ℝ)) _)) (hKT j hj')
    exact hh.trans_eq (by dsimp[c];ring)
  let T:ℝ:=(L:ℝ)^t/8
  have hBudget:2*T*(1+∑j∈I,b j/a j)≤S.card:=by
    change _ ≤ ((wwGridBlock L 0).card:ℝ)
    rw [wwGridBlock_card,Nat.cast_pow]
    simpa only [T,I,b,a,W,L,Nat.cast_pow] using wwFill_dyadic_budget n ht ht2
  obtain ⟨A,hAS,U,hAn,hAU,hMass,hBound⟩:=ww_actual_translate_fill I B a b c P S hP hS
    hBlock ha hb hc hSize hCopy (div_nonneg (Real.rpow_nonneg (by positivity : 0≤(L:ℝ)) _) (by norm_num)) hBudget
  have hUH:U⊆H:=by
    intro p hp
    obtain ⟨q,hq,hpq⟩:=Finset.mem_biUnion.mp (hAU hp)
    exact wwGridBlock_zero_add P hBox (hAS hq) hpq
  have hAe:2*T/(P.card:ℝ)+1=(L:ℝ)^t/(4*(P.card:ℝ))+1:=by dsimp[T];ring
  refine ⟨A,hAS,U,hAn.trans_eq hAe,hAU,hUH,hMass,?_⟩
  intro j hj q
  let X:=U.filter (fun p=>rwParent (W j) p=q)
  have hjI:j∈I:=Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  by_cases hX:X.Nonempty
  · obtain ⟨p,hp⟩:=hX
    obtain ⟨hpU,hpq⟩:=Finset.mem_filter.mp hp
    have hQ:wwGridBlock (W j) q∈B j:=Finset.mem_image.mpr ⟨q,Finset.mem_image.mpr ⟨p,hUH hpU,hpq⟩,rfl⟩
    have hh:=hBound j hjI _ hQ
    rw [wwGridBlock_count_eq (hW j)] at hh
    exact hh.trans_eq (by dsimp[a,c,W];ring)
  · have he:X=∅:=Finset.not_nonempty_iff_eq_empty.mp hX
    change (X.card:ℝ)≤_
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity [hK]) (Real.rpow_nonneg (by positivity) _)

end
end R532
