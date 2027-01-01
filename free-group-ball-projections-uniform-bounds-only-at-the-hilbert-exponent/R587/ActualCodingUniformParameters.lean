module
public import R587.ActualCodingGapProduct
public import R587.ActualCodingGoodBounds
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator

theorem coding_power_two {K:ℕ}(hK:3≤K):1+2*K≤2^K:=by
  induction K, hK using Nat.le_induction with
  | base=>decide
  | succ K hK ih=>
    rw [pow_succ]
    omega

theorem coding_K_exists (A₀:ℝ):∃ K:ℕ,3≤K ∧ A₀+1≤(K:ℝ) ∧ 1+2*K≤2^K:=by
  let K:=max 3 ⌈A₀+1⌉₊
  have hK:3≤K:=le_max_left ..
  exact ⟨K,hK,(Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈A₀+1⌉₊),coding_power_two hK⟩

theorem coding_M_exists {A₀ η:ℝ}(hA:0<A₀)(hη:0<η):
    ∃ M₀:ℕ, ∀ M≥M₀, 2≤M ∧ 2≤A₀*(M:ℝ)^3 ∧ 2≤η*M:=by
  let M₀:=max 2 ⌈max (2/A₀) (2/η)⌉₊
  refine ⟨M₀,fun M hM=>?_⟩
  have hm:2≤M:=(le_max_left ..).trans hM
  have hm1:(1:ℝ)≤M:=by exact_mod_cast (show 1≤M by omega)
  have hmc:(max (2/A₀) (2/η):ℝ)≤M:=
    (Nat.le_ceil _).trans (by
       exact_mod_cast (le_max_right 2 ⌈max (2/A₀) (2/η)⌉₊).trans hM)
  have hm3:(M:ℝ)≤(M:ℝ)^3:=by
    simpa using pow_le_pow_right₀ hm1 (show 1≤(3:ℕ) by decide)
  refine ⟨hm,?_,?_⟩
  · have H:2/A₀≤M:=(le_max_left ..).trans hmc
    have :=(div_le_iff₀ hA).mp (H.trans hm3)
    linarith
  · have H:2/η≤M:=(le_max_right ..).trans hmc
    have :=(div_le_iff₀ hη).mp H
    linarith

theorem coding_good_degree {A₀ C₁:ℝ}{M c d K:ℕ}(hA:0<A₀)(hM:0<M)
    (hK:A₀+1≤(K:ℝ))(hc:(c:ℝ)≤C₁*codingN M)
    (hd:|(d:ℝ)-c|≤(codingK A₀ M:ℝ)/4):
    (d:ℝ)≤(C₁+K)*(M:ℝ)^4 ∧ (d:ℝ)+1≤(C₁+K+1)*codingN M ∧
      |(d:ℝ)-c|≤(K:ℝ)*(M:ℝ)^3:=by
  have hk:((codingK A₀ M):ℝ)≤(K:ℝ)*(M:ℝ)^3:=by
    exact_mod_cast codingK_natUpper hA hM hK
  have h₁:1≤(M:ℝ):=by exact_mod_cast hM
  have h₄:1≤(M:ℝ)^4:=one_le_pow₀ h₁
  have h₃:(M:ℝ)^3≤(M:ℝ)^4:=pow_le_pow_right₀ h₁ (by norm_num)
  have hK₀:(0:ℝ)≤K:=by positivity
  have hspread:|(d:ℝ)-c|≤(K:ℝ)*(M:ℝ)^3:=by
    linarith [show (0:ℝ)≤(codingK A₀ M:ℝ) by positivity]
  have hdeg:((d:ℝ)-c)≤(K:ℝ)*(M:ℝ)^4:=
    (le_abs_self _).trans (hspread.trans (mul_le_mul_of_nonneg_left h₃ hK₀))
  unfold codingN at hc ⊢
  push_cast at hc ⊢
  refine ⟨by nlinarith,by nlinarith,hspread⟩

theorem coding_deviation_constants {A₀ C₁ η:ℝ}{M K:ℕ}
    (hA:0<A₀)(hC:0≤C₁)(hη:0<η)(hM:2≤M)(hK:A₀+1≤(K:ℝ))
    (D:SmallRadialProjection (codingK A₀ M)):
    let n:=codingN M
    let k:=codingK A₀ M
    let C₂:=C₁+K+1
    let U:=5*(K+1)*gapMeanConstant 7 C₂ (η/2)
    let G:=gapConcentrationC 7 C₂ (η/2)*(K+1)*(1+5/A₀)
    let μ:=actualGapCenter 7 C₂ (η/2) n D (isolatedLengthReal n k)
    0≤U ∧ 0≤G ∧ 0≤μ ∧ μ≤U*(M:ℝ)^2 ∧
      gapConcentrationC 7 C₂ (η/2)*n*gapRoot k*(1+Real.log (2*n)/k)≤G*(M:ℝ)^5:=by
  dsimp only
  have hMp:0<M:=by omega
  have hN:2≤codingN M:=by unfold codingN; nlinarith [Nat.pow_le_pow_left hM 4]
  have hC₂:0≤C₁+K+1:=by positivity
  have he:0<η/2:=by positivity
  obtain ⟨_,_,hU,hG⟩:=gapConcentration_parameter_bounds (C₀:=7) (by norm_num) hC₂ he
  obtain ⟨hμ,hμb⟩:=actualGapCenter_bound (C₀:=7) (by norm_num) hC₂ he hN D
    (isolatedLengthReal (codingN M) (codingK A₀ M)) isolatedLengthReal_nonneg isolatedLengthReal_le
  have hr:=codingRoot_upper hA hMp hK D
  have hl:=codingN_log_upper hMp
  have hl₀:0≤Real.log (2*(codingN M:ℝ)):=by
    apply Real.log_nonneg
    have hh:(2:ℝ)≤codingN M:=by exact_mod_cast hN
    linarith
  have hkp:0<(codingK A₀ M:ℝ):=(mul_pos hA (by positivity)).trans_le (codingK_bounds hA hMp).1
  have hm1:1≤(M:ℝ):=by exact_mod_cast hMp
  have hratio:Real.log (2*(codingN M:ℝ))/codingK A₀ M≤5/A₀:=by
    apply (div_le_iff₀ hkp).mpr
    have hm3:(M:ℝ)≤(M:ℝ)^3:=by
      simpa using pow_le_pow_right₀ hm1 (show 1≤(3:ℕ) by decide)
    calc
      _≤5*(M:ℝ):=hl
      _≤5*(M:ℝ)^3:=by gcongr
      _=(5/A₀)*(A₀*(M:ℝ)^3):=by field_simp
      _≤_:=mul_le_mul_of_nonneg_left (codingK_bounds hA hMp).1 (by positivity)
  refine ⟨by positivity,by positivity,hμ,?_,?_⟩
  · calc
      _≤_:=hμb
      _≤gapMeanConstant 7 (C₁+K+1) (η/2)*((K+1)*M)*(5*M):=by gcongr
      _=_:=by ring
  · calc
      _≤gapConcentrationC 7 (C₁+K+1) (η/2)*codingN M*((K+1)*M)*(1+5/A₀):=by gcongr
      _=_:=by unfold codingN;push_cast;ring

theorem coding_L_positive {k c M N P₀:ℕ}{μ U C₁ K:ℝ}
    (hM:0<M)(hP:0<P₀)(hμ:0≤μ)(hU:μ≤U*(M:ℝ)^2)(hU0:0≤U)
    (hC₁:0≤C₁)(hK:0≤K)(hk:(k:ℝ)≤K*(M:ℝ)^3)(hc:(c:ℝ)≤C₁*(M:ℝ)^4)
    (hN:((P₀:ℝ)*(K+C₁+1)+(C₁+1)*U)*(M:ℝ)^8≤N):
    0<chosenL (((c:ℝ)+1)*μ) k c N:=by
  have hm1:(1:ℝ)≤M:=by exact_mod_cast hM
  have hm4:1≤(M:ℝ)^4:=one_le_pow₀ hm1
  have hpow₃₄:(M:ℝ)^3≤(M:ℝ)^4:=pow_le_pow_right₀ hm1 (by norm_num)
  have hpow₆₈:(M:ℝ)^6≤(M:ℝ)^8:=pow_le_pow_right₀ hm1 (by norm_num)
  have hden:(k:ℝ)+1+c≤(K+C₁+1)*(M:ℝ)^4:=by
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hpow₃₄)]
  have hcμ:((c:ℝ)+1)*μ≤(C₁+1)*U*(M:ℝ)^6:=by
    calc
      _≤((C₁+1)*(M:ℝ)^4)*(U*(M:ℝ)^2):=mul_le_mul (by nlinarith) hU hμ (by positivity)
      _=_:=by ring
  have hNL:((P₀*M^4:ℕ):ℝ)*(k+1+c)+((c:ℝ)+1)*μ≤N:=by
    push_cast
    calc
      _≤((P₀:ℝ)*(M:ℝ)^4)*((K+C₁+1)*(M:ℝ)^4)+(C₁+1)*U*(M:ℝ)^6:=
        add_le_add (mul_le_mul_of_nonneg_left hden (by positivity)) hcμ
      _≤((P₀:ℝ)*(M:ℝ)^4)*((K+C₁+1)*(M:ℝ)^4)+(C₁+1)*U*(M:ℝ)^8:=
        add_le_add_right (mul_le_mul_of_nonneg_left hpow₆₈ (show 0≤(C₁+1)*U by positivity)) _
      _=((P₀:ℝ)*(K+C₁+1)+(C₁+1)*U)*(M:ℝ)^8:=by ring
      _≤N:=hN
  exact (Nat.mul_pos hP (Nat.pow_pos hM)).trans_le (chosenL_ge hNL)

end PaperGenerator
end R587
