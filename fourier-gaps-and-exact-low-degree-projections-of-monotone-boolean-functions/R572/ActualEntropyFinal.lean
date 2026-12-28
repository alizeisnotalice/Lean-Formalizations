module
public import R572.ActualEntropySelection
public import R572.ActualGapFinal
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem two_pow_ge_nat (n:ℕ):n≤2^n := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [pow_succ]
    have hp:0<2^n:=by positivity
    omega

theorem actual_entropy_upper :
    ∃ C:ℝ,0<C∧∃N:ℕ,2≤N∧∀n≥N,∀J:ℝ,0≤J→
    ∀ F:Finset (BoolFunction n),(∀f∈F,Monotone f∧totalInfluence f≤J) →
      Real.log (F.card:ℝ)≤C*(J+Real.log n)/n*(2:ℝ)^n := by
  have hLog:0<Real.log 2:=Real.log_pos (by norm_num)
  let D:ℝ:=32+2/Real.log 2
  have hD:0<D:=by unfold D;positivity
  have hSmall:∀ᶠ x:ℝ in atTop, ‖Real.log x‖≤(1/24:ℝ)*‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by norm_num)
  obtain ⟨R,hR⟩:=eventually_atTop.mp hSmall
  obtain ⟨N0,hN0⟩:=exists_nat_gt R
  let N:=max N0 196608
  refine ⟨4*Real.log 2*D,by positivity,N,by have h:=le_max_right N0 196608;change 196608≤N at h;omega,?_⟩
  intro n hn J hJ F hF
  have hnBig:196608≤n:=(le_max_right _ _).trans hn
  have hNp:0<(n:ℝ):=by positivity
  have hn1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have hLogn:Real.log 2≤Real.log (n:ℝ):=Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤n by omega))
  have hn0:(N0:ℝ)≤n:=by exact_mod_cast ((le_max_left N0 196608).trans hn)
  have hSmallN:=hR (n:ℝ) (hN0.le.trans hn0)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn1),abs_of_nonneg hNp.le] at hSmallN
  let p:ℝ:=24*Real.log n/n
  have hp:p∈Icc (0:ℝ) 1 := by
    unfold p
    refine ⟨by positivity [Real.log_nonneg hn1],(div_le_iff₀ hNp).mpr ?_⟩
    linarith
  have hTail:2*Real.exp (-(n:ℝ)/8)≤1/(n:ℝ) := by
    have H:=exp_inverse_fourth (show 0<(n:ℝ)/8 by positivity)
    rw [←neg_div] at H
    have he:24/((n:ℝ)/8)^4=98304/(n:ℝ)^4:=by ring
    rw [he] at H
    have hnBigR:(196608:ℝ)≤n:=by exact_mod_cast hnBig
    have hn3:(n:ℝ)≤(n:ℝ)^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg (n:ℝ)),sq_nonneg ((n:ℝ)-1)]
    calc
      _ ≤ 2*(98304/(n:ℝ)^4) := mul_le_mul_of_nonneg_left H (by norm_num)
      _ = 196608/(n:ℝ)^4 := by ring
      _ ≤ (n:ℝ)^3/(n:ℝ)^4 := div_le_div_of_nonneg_right (hnBigR.trans hn3) (by positivity)
      _ = _ := by field_simp
  have hExp:Real.exp (-p*(n:ℝ)/8)≤1/(n:ℝ) := by
    have he:-p*(n:ℝ)/8=-(3:ℝ)*Real.log n:=by unfold p;field_simp <;> ring
    rw [he,show -(3:ℝ)*Real.log n=-(3*Real.log n) by ring,Real.exp_neg]
    have hE:Real.exp (3*Real.log (n:ℝ))=(n:ℝ)^3 := by
      rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.exp_natCast_mul,Real.exp_log hNp]
    rw [hE,←one_div]
    exact one_div_le_one_div_of_le hNp (by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg (n:ℝ)),sq_nonneg ((n:ℝ)-1)])
  let B:=D*(J+Real.log (n:ℝ))/n*(2:ℝ)^n
  have hB:1≤B := by
    have hPower:(n:ℝ)≤(2:ℝ)^n:=by exact_mod_cast two_pow_ge_nat n
    have h1:D*(J+Real.log (n:ℝ))≥1 := by
      unfold D
      have hE:(32+2/Real.log 2)*Real.log 2=32*Real.log 2+2:=by field_simp
      have hSum:Real.log 2≤J+Real.log (n:ℝ):=by linarith
      have H:=mul_le_mul_of_nonneg_left hSum hD.le
      change (32+2/Real.log 2)*Real.log 2≤(32+2/Real.log 2)*(J+Real.log (n:ℝ)) at H
      rw [hE] at H
      linarith
    unfold B
    calc
      (1:ℝ)=1/n*(n:ℝ) := by field_simp
      _ ≤ (D*(J+Real.log (n:ℝ))/n)*(2:ℝ)^n :=
        mul_le_mul (div_le_div_of_nonneg_right h1 hNp.le) hPower hNp.le (by positivity [Real.log_nonneg hn1])
  have hCost:∀ f∈F,finiteExpectation (sampleLaw n p) (fun ω=>(sampleCost (sampleVertices ω) f:ℝ))≤B := by
    intro f hf
    have hJf:totalInfluence f≤J:=(hF f hf).2
    have hA:=sampleCost_expected (by omega :0<n) hp f
    have hBnd:p+2*Real.exp (-(n:ℝ)/8)+8/(n:ℝ)*totalInfluence f+Real.exp (-p*(n:ℝ)/8)≤
      D*(J+Real.log (n:ℝ))/n := by
      have h1:=mul_le_mul_of_nonneg_left hJf (by positivity : 0≤8/(n:ℝ))
      have h2:2≤(2/Real.log 2)*(J+Real.log (n:ℝ)) := by
        have H:=mul_le_mul_of_nonneg_left (show Real.log 2≤J+Real.log (n:ℝ) by linarith) (by positivity : 0≤2/Real.log 2)
        have he:2/Real.log 2*Real.log 2=2:=by field_simp
        rw [he] at H
        exact H
      have h3:(p+1/(n:ℝ)+8/(n:ℝ)*J+1/(n:ℝ)) = (24*Real.log (n:ℝ)+8*J+2)/n := by unfold p;ring
      calc
        _ ≤ p+1/(n:ℝ)+8/(n:ℝ)*J+1/(n:ℝ) := by linarith
        _ = _ := h3
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hNp.le
          unfold D
          nlinarith [show 0≤Real.log (n:ℝ) by positivity [Real.log_nonneg hn1]]
    exact hA.trans (mul_le_mul_of_nonneg_right hBnd (by positivity))
  have h:=entropy_by_expected_cost F (fun f hf=>(hF f hf).1) hp hB hCost
  unfold B at h
  convert h using 1 <;> ring

def equalGapFunctions (n d:ℕ) (J:ℝ):Finset (BoolFunction n):=
  Finset.univ.filter (fun f=>Monotone f∧balanced f∧equalInfluence f J∧totalInfluence f=J∧gap f d)

theorem equalGapFunctions_card (n d:ℕ) (J:ℝ) :
    (equalGapFunctions n d J).card=equalGapCount n d J := by
  rw [←Fintype.card_coe,←Nat.card_eq_fintype_card]
  unfold equalGapCount
  apply Nat.card_congr
  refine
    { toFun:=fun f=>⟨f.val,(Finset.mem_filter.mp f.property).2⟩
      invFun:=fun f=>⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl}

theorem actual_equalGap_entropy_upper :
    ∃ C:ℝ,0<C∧∃N:ℕ,2≤N∧∀n≥N,∀d:ℕ,1≤d→∀J:ℝ,0<J→0<equalGapCount n d J→
      Real.log (equalGapCount n d J:ℝ)≤C*(J/n)*(2:ℝ)^n := by
  obtain ⟨C,hC,N,hN,hEntropy⟩:=actual_entropy_upper
  obtain ⟨c,K,hc,hK,hNecessary⟩:=actual_counts_necessary
  refine ⟨C*(1+1/c),by positivity,N,hN,?_⟩
  intro n hn d hd J hJ hCount
  unfold equalGapCount at hCount
  obtain ⟨f⟩:=(Nat.card_pos_iff.mp hCount).1
  have hLow: c*((d:ℝ)+Real.log n)≤J:=(hNecessary n d (hN.trans hn) hd J hJ f.val f.property.1 f.property.2.1 f.property.2.2.1 f.property.2.2.2.2).1
  have hCd:0≤c*(d:ℝ):=by positivity
  have hLog:Real.log n≤J/c:=(le_div_iff₀ hc).mpr (by nlinarith)
  have hF:=hEntropy n hn J hJ.le (equalGapFunctions n d J) (fun f hf=>let H:=(Finset.mem_filter.mp hf).2;⟨H.1,H.2.2.2.1.le⟩)
  rw [equalGapFunctions_card] at hF
  calc
    _ ≤ _ := hF
    _ ≤ C*(J+J/c)/n*(2:ℝ)^n :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hLog) hC.le) (by positivity)) (by positivity)
    _ = _ := by ring

theorem actual_theorem_counts :
    (∃ c C:ℝ,0<c∧0<C∧∀ n d:ℕ,2≤n→1≤d→∀J:ℝ,0<J →
      ∀ f:BoolFunction n,Monotone f→balanced f→equalInfluence f J → gap f d →
      c*((d:ℝ)+Real.log n)≤J∧J≤C*Real.sqrt ((n:ℝ)/d)) ∧
    (∃ c C K:ℝ,0<c∧0<C∧0<K∧∃N:ℕ,∀n≥N,∀d:ℕ,2≤d→∀J:ℝ,0<J→feasible K n d J →
      integerMoments d (affine (1/2:ℝ) (J/n):Cube n→ℝ) →
      0<equalGapCount n d J ∧
      c*(J/n)*(2:ℝ)^n≤Real.log (equalGapCount n d J) ∧
      Real.log (equalGapCount n d J)≤C*(J/n)*(2:ℝ)^n) := by
  refine ⟨actual_counts_necessary,?_⟩
  obtain ⟨c,K,hc,hK,N1,hLower⟩:=actual_realization_affine_card_lower
  obtain ⟨C,hC,N2,hN2,hUpper⟩:=actual_equalGap_entropy_upper
  refine ⟨c,C,K,hc,hC,hK,max N1 N2,?_⟩
  intro n hn d hd J hJ hF hInt
  have hL:=hLower n ((le_max_left _ _).trans hn) d hd J hJ hF hInt
  have hPos:0<equalGapCount n d J:=by exact_mod_cast (lt_of_lt_of_le (Real.exp_pos _) hL)
  have hLog:=Real.log_le_log (Real.exp_pos _) hL
  rw [Real.log_exp] at hLog
  exact ⟨hPos,hLog,hUpper n ((le_max_right _ _).trans hn) d (by omega) J hJ hPos⟩

end R572
