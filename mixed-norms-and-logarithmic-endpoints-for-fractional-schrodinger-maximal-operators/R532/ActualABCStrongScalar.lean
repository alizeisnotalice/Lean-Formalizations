module
public import R532.ActualABCAsymBSGDilated
public import R532.ActualABCWeakUnconditional
@[expose] public section
namespace R532.OS29
open Finset Set Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem abc_strong_scalar_gap (n:ℕ){α σ ζ P a M:ℝ}
    (ha:0≤a)(haU:a≤(delta n)^(-α))(hM:0<M)
    (hSmall:(1344*256*8*8192^2*32^σ)*((n+1:ℝ)^2*(delta n)^(σ-α-(64+28*P)*ζ))<1):
    let δ:=delta n
    let p:=δ^ζ
    let K:=δ^(-ζ)
    let θ:=p^8/(512*K)
    let κ:=δ^(14*ζ)
    let L:=δ^(-28*ζ)
    let B:=δ^(-7*ζ)
    1344*(16*K/p^4)^2*a*δ^σ*(((n+1:ℝ)^2*(8*L^P)*(B*B)*32^σ)*M^2/κ)<
      ((p^4/16)*θ*M)^2:=by
  dsimp only
  let δ:=delta n
  have hd:0<δ:=delta_pos n
  have hθeq:(δ^ζ)^8/(512*δ^(-ζ))=δ^(9*ζ)/512:=by
    rw[div_eq_mul_inv,mul_inv,←Real.rpow_neg hd.le,neg_neg]
    change (delta n^ζ)^8*((512:ℝ)⁻¹*δ^ζ)=_
    rw[abc_delta_pow_nat]
    change δ^(ζ*8)*((512:ℝ)⁻¹*δ^ζ)=_
    rw[show δ^(ζ*8)*((512:ℝ)⁻¹*δ^ζ)=(δ^(ζ*8)*δ^ζ)/512 by ring,←Real.rpow_add hd]
    congr 1 <;> ring
  have hR:(((δ^ζ)^4/16)*(δ^(9*ζ)/512)*M)^2=δ^(26*ζ)*M^2/8192^2:=by
    rw[abc_delta_pow_nat]
    change (δ^(ζ*4)/16*(δ^(9*ζ)/512)*M)^2=_
    rw[show δ^(ζ*4)/16*(δ^(9*ζ)/512)*M=(δ^(ζ*4)*δ^(9*ζ))*M/8192 by ring,←Real.rpow_add hd]
    rw[div_pow,mul_pow,←Real.rpow_natCast,←Real.rpow_mul hd.le]
    congr 1 <;> ring
  change 1344*(16*δ^(-ζ)/(δ^ζ)^4)^2*a*δ^σ*(((n+1:ℝ)^2*(8*(δ^(-28*ζ))^P)*(δ^(-7*ζ)*δ^(-7*ζ))*32^σ)*M^2/δ^(14*ζ))<
      (((δ^ζ)^4/16)*((δ^ζ)^8/(512*δ^(-ζ)))*M)^2
  rw[hθeq,hR]
  have hU:1344*(16*δ^(-ζ)/(δ^ζ)^4)^2*a*δ^σ*(((n+1:ℝ)^2*(8*(δ^(-28*ζ))^P)*(δ^(-7*ζ)*δ^(-7*ζ))*32^σ)*M^2/δ^(14*ζ))
    ≤ (1344*256*8*32^σ)*((n+1:ℝ)^2)*M^2*δ^(σ-α-(38+28*P)*ζ):=by
    have hA:=mul_le_mul_of_nonneg_right haU (show 0≤1344*(16*δ^(-ζ)/(δ^ζ)^4)^2*δ^σ*(((n+1:ℝ)^2*(8*(δ^(-28*ζ))^P)*(δ^(-7*ζ)*δ^(-7*ζ))*32^σ)*M^2/δ^(14*ζ)) by positivity)
    refine (by nlinarith only[hA] : _≤1344*(16*δ^(-ζ)/(δ^ζ)^4)^2*δ^(-α)*δ^σ*(((n+1:ℝ)^2*(8*(δ^(-28*ζ))^P)*(δ^(-7*ζ)*δ^(-7*ζ))*32^σ)*M^2/δ^(14*ζ))).trans_eq ?_
    rw[←Real.rpow_mul hd.le,abc_delta_pow_nat]
    have he:(16*δ^(-ζ)/(δ^(ζ*4)))^2=256*δ^(-10*ζ):=by
      rw[div_eq_mul_inv,←Real.rpow_neg hd.le,show 16*δ^(-ζ)*δ^(-(ζ*4))=16*(δ^(-ζ)*δ^(-(ζ*4))) by ring,←Real.rpow_add hd,mul_pow,abc_delta_pow_nat]
      change (16:ℝ)^2*δ^((-ζ + -(ζ*4))*2)=_
      congr 1 <;> ring
    norm_num only[Nat.cast_ofNat]
    rw[he,div_eq_mul_inv,←Real.rpow_neg hd.le]
    calc
      _=(1344*256*8*32^σ)*((n+1:ℝ)^2)*M^2*(δ^(-10*ζ)*δ^(-α)*δ^σ*δ^(-28*ζ*P)*δ^(-7*ζ)*δ^(-7*ζ)*δ^(-(14*ζ))):=by ring
      _=_:=by
        have hExp:-10*ζ + -α + σ + -28*ζ*P + -7*ζ + -7*ζ + -(14*ζ)=σ-α-(38+28*P)*ζ:=by ring
        simp only[←Real.rpow_add hd]
        rw[hExp];ring
  refine hU.trans_lt ?_
  change (1344*256*8*32^σ)*((n+1:ℝ)^2)*M^2*δ^(σ-α-(38+28*P)*ζ)<_
  have he:δ^(σ-α-(38+28*P)*ζ)=δ^(σ-α-(64+28*P)*ζ)*δ^(26*ζ):=by rw[←Real.rpow_add hd];congr 1;ring
  rw[he]
  have H:=mul_lt_mul_of_pos_right hSmall (show 0<δ^(26*ζ)*M^2 by positivity)
  nlinarith only[H]

theorem abcPhysical_card_le_delta2 (n:ℕ)(hn:1≤n)(X:Finset ℤ)
    (hX:∀x∈X,delta n*(x:ℝ)∈Icc (0:ℝ) 1):
    (X.card:ℝ)≤(delta n)^(-2:ℝ):=by
  have hd:=delta_pos n
  have hp:=delta_mul_pow n
  have hi:X⊆Finset.Icc (0:ℤ) (2^n):=by
    intro x hx
    obtain ⟨hl,hu⟩:=hX x hx
    rw[Finset.mem_Icc]
    constructor
    · exact_mod_cast (nonneg_of_mul_nonneg_right hl hd)
    · have H:delta n*(x:ℝ)≤delta n*(2:ℝ)^n:=hu.trans_eq hp.symm
      exact_mod_cast (le_of_mul_le_mul_left H hd)
  have hcard:(X.card:ℝ)≤(2:ℝ)^n+1:=by
    have H:=Finset.card_le_card hi
    rw[Int.card_Icc,show (2:ℤ)^n+1-0=2^n+1 by ring] at H
    have hpn:0≤(2:ℤ)^n+1:=by positivity
    have H':(X.card:ℤ)≤(((2:ℤ)^n+1).toNat:ℤ):=Int.ofNat_le.mpr H
    rw[Int.toNat_of_nonneg hpn] at H'
    exact_mod_cast H' 
  have hpow:2≤(2:ℝ)^n:=by simpa using pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hn
  have hEq:(delta n)^(-2:ℝ)=((2:ℝ)^n)^2:=by
    rw[delta,←Real.rpow_intCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    push_cast
    congr 1 <;> ring
  rw[hEq]
  exact hcard.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (show 0≤(2:ℝ)^n by positivity)])
end
end R532.OS29
