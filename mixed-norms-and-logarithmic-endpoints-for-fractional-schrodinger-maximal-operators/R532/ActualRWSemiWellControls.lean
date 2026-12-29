module
public import R532.ActualRWSemiWellInduction

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwScale_as_rpow (M:ℕ):rwScale 2 M=(2:ℝ)^(-(M:ℝ)):=by
  unfold rwScale
  push_cast
  rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]

theorem rwSemiWell_large_controls {η A B:ℝ}(hη:0<η)(hη':η<1/2)(hA:1≤ A)(hB:0≤ B):
    ∃M₀:ℕ,∀M≥ M₀,∀H:ℕ,η*M≤(H:ℝ)→(H:ℝ)≤η*M+1→
      ∃s:ℕ,3≤ s∧ s≤ H∧(s:ℝ)≤η*M/100∧
        A*(2:ℝ)^H*rwScale 2 M≤(rwScale 2 (M+s))^(1-2*η)∧
        448*(B+1)*(rwLowLevels (2^s):ℝ)≤126*(2:ℝ)^(2*H)∧
        2016*(B+1)*(rwLowLevels (2^s):ℝ)≤(2:ℝ)^(2*η*s)∧
        458752*B*(B+1)^2*(rwLowLevels (2^s):ℝ)^2*63^2≤(2:ℝ)^(5*η*s):=by
  let C:=448*(B+1)+2016*(B+1)+458752*B*(B+1)^2*63^2
  have hC:0≤ C:=by dsimp[C];positivity
  obtain ⟨s₀,hS₀⟩:=rwDyadic_poly_eventual hη C hC 2
  obtain ⟨m₀,hM₀⟩:=rwDyadic_poly_eventual (show 0<η/2 by positivity) A (zero_le_one.trans hA) 0
  obtain ⟨M₀,hM₀'⟩:=exists_nat_gt (max (m₀:ℝ) (100*((s₀:ℝ)+5)/η))
  refine ⟨M₀,?_⟩
  intro M hM H hH hH'
  let s:=⌊η*(M:ℝ)/100⌋₊
  have hM':(M₀:ℝ)≤ M:=by exact_mod_cast hM
  have hm: m₀≤ M:=by exact_mod_cast (show (m₀:ℝ)≤ M from (le_max_left _ _).trans (hM₀'.le.trans hM'))
  have hBig:100*((s₀:ℝ)+5)<η*(M:ℝ):=by
    have H:100*((s₀:ℝ)+5)/η<(M:ℝ):=(lt_of_le_of_lt (le_max_right _ _) hM₀').trans_le hM'
    exact (div_lt_iff₀ hη).1 H |>.trans_eq (mul_comm _ _)
  have hsL:=Nat.lt_floor_add_one (η*(M:ℝ)/100)
  have hsU:=Nat.floor_le (show 0≤η*(M:ℝ)/100 by positivity)
  change η*(M:ℝ)/100<(s:ℝ)+1 at hsL
  change (s:ℝ)≤η*(M:ℝ)/100 at hsU
  have hs₀:s₀≤ s:=by exact_mod_cast (show (s₀:ℝ)≤ s by linarith only [hBig,hsL])
  have hs3:3≤ s:=by exact_mod_cast (show (3:ℝ)≤ s by linarith only [hBig,hsL,(Nat.cast_nonneg s₀ : 0≤(s₀:ℝ))])
  have hsH:s≤ H:=by exact_mod_cast (show (s:ℝ)≤ H by linarith only [hsU,hH,show 0≤η*(M:ℝ) by positivity])
  have hLarge:=hS₀ s hs₀
  have hBaseM:A≤(2:ℝ)^((η/2)*M):=by simpa only [pow_zero,mul_one] using hM₀ M hm
  have hL:((rwLowLevels (2^s):ℕ):ℝ)≤(s:ℝ)+3:=by exact_mod_cast rwLowLevels_pow_le s
  have hL0:0≤((rwLowLevels (2^s):ℕ):ℝ):=Nat.cast_nonneg _
  have hL':((rwLowLevels (2^s):ℕ):ℝ)≤((s:ℝ)+3)^2:=by nlinarith only [hL,(Nat.cast_nonneg s : 0≤(s:ℝ))]
  have hL2:((rwLowLevels (2^s):ℕ):ℝ)^2≤((s:ℝ)+3)^2:=pow_le_pow_left₀ hL0 hL 2
  have hB':0≤ B+1:=by linarith
  have hLag:0≤η*s:=by positivity
  have hP:((s:ℝ)+3)^2≥0:=sq_nonneg _
  have hR:448*(B+1)*(rwLowLevels (2^s):ℝ)≤(2:ℝ)^(η*s):=by
    apply (mul_le_mul_of_nonneg_left hL' (by positivity : 0≤448*(B+1))).trans
    exact (mul_le_mul_of_nonneg_right (show 448*(B+1)≤ C by dsimp[C];nlinarith only [show 0≤2016*(B+1) by positivity,show 0≤458752*B*(B+1)^2*63^2 by positivity]) hP).trans hLarge
  have hD:2016*(B+1)*(rwLowLevels (2^s):ℝ)≤(2:ℝ)^(η*s):=by
    apply (mul_le_mul_of_nonneg_left hL' (by positivity : 0≤2016*(B+1))).trans
    exact (mul_le_mul_of_nonneg_right (show 2016*(B+1)≤ C by dsimp[C];nlinarith only [show 0≤448*(B+1) by positivity,show 0≤458752*B*(B+1)^2*63^2 by positivity]) hP).trans hLarge
  have hLow:458752*B*(B+1)^2*(rwLowLevels (2^s):ℝ)^2*63^2≤(2:ℝ)^(η*s):=by
    calc
      _=(458752*B*(B+1)^2*63^2)*(rwLowLevels (2^s):ℝ)^2:=by ring
      _≤(458752*B*(B+1)^2*63^2)*((s:ℝ)+3)^2:=mul_le_mul_of_nonneg_left hL2 (by positivity)
      _≤ C*((s:ℝ)+3)^2:=mul_le_mul_of_nonneg_right (by dsimp[C];nlinarith only [show 0≤448*(B+1) by positivity,show 0≤2016*(B+1) by positivity]) hP
      _≤_:=hLarge
  refine ⟨s,hs3,hsH,hsU,?_,?_,?_,?_⟩
  · have hExponent:(η/2)*(M:ℝ)+(H:ℝ)-(M:ℝ)≤-(1-2*η)*((M:ℝ)+(s:ℝ)):=by
      have hX: (1-2*η)*(s:ℝ)≤η*(M:ℝ)/100:=
        (mul_le_of_le_one_left (Nat.cast_nonneg s) (by linarith : 1-2*η≤1)).trans hsU
      nlinarith only [hBig,hH',hX,(Nat.cast_nonneg s₀ : 0≤(s₀:ℝ))]
    rw [rwScale_as_rpow,rwScale_real_threshold,Nat.cast_add,←Real.rpow_natCast]
    calc
      _≤(2:ℝ)^((η/2)*M)*(2:ℝ)^(H:ℝ)*(2:ℝ)^(-(M:ℝ)):=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBaseM (by positivity)) (by positivity)
      _=(2:ℝ)^((η/2)*M+(H:ℝ)-(M:ℝ)):=by rw [←Real.rpow_add (by norm_num : 0<(2:ℝ)),←Real.rpow_add (by norm_num : 0<(2:ℝ)),sub_eq_add_neg]
      _≤_:=Real.rpow_le_rpow_of_exponent_le (by norm_num) hExponent
  · apply hR.trans
    have hE:η*(s:ℝ)≤(2*H:ℕ):=by
      have hSH:(s:ℝ)≤ H:=by exact_mod_cast hsH
      push_cast
      nlinarith only [hSH,hη',(Nat.cast_nonneg s : 0≤(s:ℝ))]
    rw [←Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hE).trans (by
      exact (le_mul_of_one_le_left (by positivity) (by norm_num)))
  · exact hD.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hLag]))
  · exact hLow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hLag]))

theorem rwSemiWell_uniform_coefficients {η A L:ℝ}(hη:0<η)(hA:1≤ A)(hL:0<L):
    ∃C:ℝ,1≤ C∧∀M H N s:ℕ,M≤ N→ s≤ H→(H:ℝ)≤η*M+1→
      8000000*A*(2:ℝ)^(2*H)*(M+1)*126*(2:ℝ)^(2*H)≤ C*(rwScale 2 N)^(-5*η) ∧
      64*L^2*536000000*126*63^2*A^3*(2:ℝ)^(3*H)*(2:ℝ)^s*(M+1)≤ C*(rwScale 2 N)^(-5*η):=by
  let B:=16*(8000000*A*126+64*L^2*536000000*126*63^2*A^3)
  have hB:0≤ B:=by dsimp[B];positivity
  obtain ⟨C,hC,HC⟩:=rwDyadic_poly_uniform hη B hB 1
  refine ⟨C,hC,?_⟩
  intro M H N s hMN hs hH
  have hAmp:(2:ℝ)^(4*H)≤16*(2:ℝ)^(4*η*M):=by
    rw [←Real.rpow_natCast,show (16:ℝ)=(2:ℝ)^(4:ℝ) by norm_num,←Real.rpow_add (by norm_num : 0<(2:ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hH]
  have hS:(2:ℝ)^s≤(2:ℝ)^H:=pow_le_pow_right₀ (by norm_num) hs
  have hU: (2:ℝ)^(3*H)*(2:ℝ)^s≤(2:ℝ)^(4*H):=
    (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by rw [←pow_add,show 3*H+H=4*H by omega])
  have hWeak:8000000*A*(2:ℝ)^(2*H)*(M+1)*126*(2:ℝ)^(2*H)≤ B*((M:ℝ)+3)*(2:ℝ)^(4*η*M):=by
    have hB1:8000000*A*126*16≤ B:=by dsimp[B];nlinarith only [show 0≤64*L^2*536000000*126*63^2*A^3 by positivity]
    calc
      _=(8000000*A*126)*((M:ℝ)+1)*(2:ℝ)^(4*H):=by rw [show 4*H=2*H+2*H by omega,pow_add];ring
      _≤(8000000*A*126)*((M:ℝ)+1)*(16*(2:ℝ)^(4*η*M)):=mul_le_mul_of_nonneg_left hAmp (by positivity)
      _≤_:=by
        have H:=mul_le_mul hB1 (show (M:ℝ)+1≤ M+3 by linarith) (by positivity) hB
        nlinarith only [mul_le_mul_of_nonneg_right H (show 0≤(2:ℝ)^(4*η*M) by positivity)]
  have hHigh:64*L^2*536000000*126*63^2*A^3*(2:ℝ)^(3*H)*(2:ℝ)^s*(M+1)≤ B*((M:ℝ)+3)*(2:ℝ)^(4*η*M):=by
    let K:ℝ:=64*L^2*536000000*126*63^2*A^3
    have hK:0≤ K:=by dsimp[K];positivity
    have hB1:K*16≤ B:=by dsimp[K,B];nlinarith only [show 0≤8000000*A*126 by positivity]
    calc
      _=K*((M:ℝ)+1)*((2:ℝ)^(3*H)*(2:ℝ)^s):=by dsimp[K];ring
      _≤ K*((M:ℝ)+1)*(16*(2:ℝ)^(4*η*M)):=mul_le_mul_of_nonneg_left (hU.trans hAmp) (by positivity)
      _≤_:=by
        have H:=mul_le_mul hB1 (show (M:ℝ)+1≤ M+3 by linarith) (by positivity) hB
        nlinarith only [mul_le_mul_of_nonneg_right H (show 0≤(2:ℝ)^(4*η*M) by positivity)]
  have hAll:B*((M:ℝ)+3)*(2:ℝ)^(4*η*M)≤ C*(rwScale 2 N)^(-5*η):=by
    have hCM:=HC M
    simp only [pow_one] at hCM
    calc
      _≤(C*(2:ℝ)^(η*M))*(2:ℝ)^(4*η*M):=mul_le_mul_of_nonneg_right hCM (by positivity)
      _=C*(2:ℝ)^(5*η*M):=by rw [mul_assoc,←Real.rpow_add (by norm_num : 0<(2:ℝ))]; congr 2 <;> ring
      _≤_:=by rw [rwScale_real_loss];apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) _) (zero_le_one.trans hC)
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hMN) (by positivity)
  exact ⟨hWeak.trans hAll,hHigh.trans hAll⟩

end
end R532
