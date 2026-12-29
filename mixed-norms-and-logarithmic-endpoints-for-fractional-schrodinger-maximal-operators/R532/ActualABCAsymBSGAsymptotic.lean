module
public import R532.ActualABCAsymBSG
public import R532.ActualABCAsymptotic
@[expose] public section
namespace R532.OS29
open Finset Set Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem abcTau_formula (τ:ℝ)(j:ℕ):abcTau τ j=2*(τ/2)^(2^j):=by
  induction j with
  |zero=>simp[abcTau];ring
  |succ j ih=>rw[abcTau,ih,show (2:ℕ)^(j+1)=2^j*2 by rw[pow_succ],pow_mul];ring

theorem abc_delta_pow_nat (n j:ℕ)(a:ℝ):((delta n)^a)^j=(delta n)^(a*(j:ℝ)):=by
  rw[←Real.rpow_natCast,←Real.rpow_mul (delta_pos n).le]

theorem abc_delta_nat_bound (n:ℕ)(X:Finset ℤ)(hX:(X.card:ℝ)≤(delta n)^(-3:ℝ)):
    Nat.log 2 X.card+1≤3*n+1:=by
  have H:(delta n)^(-3:ℝ)=(2:ℝ)^(3*n):=by
    rw[delta,←Real.rpow_intCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_natCast]
    push_cast
    congr 1
    ring
  rw[H] at hX
  have hN:X.card≤2^(3*n):=by exact_mod_cast hX
  have hL:=Nat.log_mono_right (b:=2) hN
  rw[Nat.log_pow (by norm_num:1<(2:ℕ))] at hL
  omega

theorem abcTau_delta_lower (n J j:ℕ){a ξ:ℝ}(ha:0<a)(hξ:0<ξ)
    (hrel:4*(2:ℝ)^(J+1)*ξ=a)(hj:j≤J+1)(hsmall:4*(delta n)^ξ≤1):
    (delta n)^a≤abcTau ((delta n)^(3*ξ)/2) j:=by
  have hd:=delta_pos n
  have hd1:=delta_le_one n
  rw[abcTau_formula]
  have H:(delta n)^(4*ξ)≤(delta n)^(3*ξ)/4:=by
    rw[show 4*ξ=3*ξ+ξ by ring,Real.rpow_add hd]
    have HH:=mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hd.le (3*ξ))
    linarith
  have hP:=pow_le_pow_left₀ (Real.rpow_nonneg hd.le (4*ξ)) H (2^j)
  rw[abc_delta_pow_nat] at hP
  have hPow:(2:ℝ)^j≤2^(J+1):=pow_le_pow_right₀ (by norm_num) hj
  have hE:4*ξ*((2:ℕ)^j:ℝ)≤a:=by
    push_cast
    rw[←hrel]
    nlinarith only[mul_le_mul_of_nonneg_left hPow hξ.le]
  have hD:=Real.rpow_le_rpow_of_exponent_ge hd hd1 hE
  calc
    _≤((delta n)^(3*ξ)/4)^(2^j):=by exact hD.trans (by simpa only[Nat.cast_pow,Nat.cast_ofNat] using hP)
    _≤2*((delta n)^(3*ξ)/2/2)^(2^j):=by
      rw[show (delta n)^(3*ξ)/2/2=(delta n)^(3*ξ)/4 by ring]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- Full δ-power form of the genuinely asymmetric BSG theorem. -/
theorem abc_asym_bsg_eventual {ζ:ℝ}(hζ:0<ζ)(hζ1:ζ≤1):
    ∃ξ:ℝ,0<ξ ∧ ∃n₀:ℕ,∀n≥n₀,∀A B:Finset ℤ,A.Nonempty→B.Nonempty→
      (A.card:ℝ)≤(delta n)^(-2:ℝ)→(B.card:ℝ)≤(delta n)^(-2:ℝ)→
      ∀R:Finset (ℤ×ℤ),R⊆A×ˢB→
      (delta n)^ξ*(A.card:ℝ)*B.card≤R.card→
      ((R.image (fun p=>p.1+p.2)).card:ℝ)≤(delta n)^(-ξ)*A.card→
      ∃A'⊆A,∃B'⊆B,(delta n)^ζ*(A.card:ℝ)≤A'.card∧
        (delta n)^ζ*(B.card:ℝ)≤B'.card∧((A'+B').card:ℝ)≤(delta n)^(-ζ)*A.card:=by
  obtain ⟨J,hJ⟩:=exists_nat_gt (80/ζ)
  have hJpos:0<J:=by have H:0<(J:ℝ):=(by positivity:0<80/ζ).trans hJ;exact_mod_cast H
  let a:=ζ/(400*(J+1:ℝ))
  let ξ:=a/(4*(2:ℝ)^(J+1))
  let l:=ζ/20
  have ha:0<a:=by dsimp[a];positivity
  have ha1:a≤1/4:=by
    dsimp[a];apply (div_le_iff₀ (by positivity:0<400*(J+1:ℝ))).2
    linarith
  have hξ:0<ξ:=by dsimp[ξ];positivity
  have hrel:4*(2:ℝ)^(J+1)*ξ=a:=by dsimp[ξ];field_simp
  have hLJ:4<l*(J:ℝ):=by
    dsimp[l]
    have H:80<ζ*(J:ℝ):=(div_lt_iff₀ hζ).mp hJ |>.trans_eq (mul_comm _ _)
    linarith
  have haEq:400*(J+1:ℝ)*a=ζ:=by dsimp[a];field_simp
  have hAexp:0<ζ-a:=by nlinarith only[haEq,ha,hJpos]
  have hBexp:0<ζ-(2*(J:ℝ)+4)*a:=by nlinarith only[haEq,ha]
  have hSexp:0<ζ-(9*l+81*a):=by dsimp[l];nlinarith only[haEq,ha]
  have H1:=abc_delta_const_small (a:=ξ) (C:=4) (e:=1) hξ zero_lt_one
  have H2:=abc_poly_delta_const_small (a:=a) (C:=3) (e:=1) ha zero_lt_one
  have H3:=abc_delta_const_small (a:=ζ-a) (C:=2) (e:=1) hAexp zero_lt_one
  have H4:=abc_delta_const_small (a:=ζ-(2*(J:ℝ)+4)*a) (C:=2^(J+2)) (e:=1) hBexp zero_lt_one
  have H5:=abc_delta_const_small (a:=ζ-(9*l+81*a)) (C:=8*(65536:ℝ)^3*256^2) (e:=1) hSexp zero_lt_one
  obtain ⟨n₀,hn₀⟩:=eventually_atTop.mp (H1.and (H2.and (H3.and (H4.and H5))))
  refine ⟨ξ,hξ,n₀,?_⟩
  intro n hn A B hA hB hAc hBc R hR hDense hSmall
  obtain ⟨h1,h2,h3,h4,h5⟩:=hn₀ n hn
  let δ:=delta n
  let τ:=δ^(3*ξ)/2
  let ν:=δ^(2*a)
  let L:=δ^(-l)
  have hδ:0<δ:=delta_pos n
  have hδ1:δ≤1:=delta_le_one n
  have hτeq:(δ^ξ)^2/(2*δ^(-ξ))=τ:=by
    rw[abc_delta_pow_nat,div_eq_mul_inv,show (2*δ^(-ξ))⁻¹=δ^ξ/2 by
      rw[mul_inv,←Real.rpow_neg hδ.le,neg_neg];ring]
    change δ^(ξ*2)*(δ^ξ/2)=δ^(3*ξ)/2
    rw[←mul_div_assoc,←Real.rpow_add hδ]
    congr 1
    ring
  have hτ0:0<τ:=by dsimp[τ];positivity
  have hτ1:τ≤1:=by
    have H':δ^(3*ξ)≤1:=Real.rpow_le_one hδ.le hδ1 (by positivity)
    dsimp[τ];linarith
  have hν:0<ν:=by dsimp[ν];positivity
  have hν1:ν≤1:=by dsimp[ν];exact Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hL:0<L:=by dsimp[L];positivity
  have hLower:∀j≤J+1,δ^a≤abcTau τ j:=fun j hj=>abcTau_delta_lower n J j ha hξ hrel hj h1.le
  have hlog:∀j≤J+1,∀X:Finset ℤ,
      (j=0∧X=B)∨(0<j∧(X.card:ℝ)≤(A.card:ℝ)/abcTau τ (j-1))→
      ν≤abcTau τ j/(Nat.log 2 X.card+1:ℕ):=by
    intro j hj X hX
    have hX3:(X.card:ℝ)≤δ^(-3:ℝ):=by
      rcases hX with ⟨_,rfl⟩|⟨hj0,hXu⟩
      · exact hBc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num))
      · calc
          _≤(A.card:ℝ)/abcTau τ (j-1):=hXu
          _≤δ^(-2:ℝ)/δ^a:=(div_le_div_of_nonneg_right hAc (abcTau_pos hτ0 (j-1)).le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (hLower (j-1) (by omega)))
          _=δ^(-2-a):=by rw[div_eq_mul_inv,←Real.rpow_neg hδ.le,←Real.rpow_add hδ];congr 1 <;> ring
          _≤δ^(-3:ℝ):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have hN:((Nat.log 2 X.card+1:ℕ):ℝ)≤3*(n+1:ℝ)^2:=by
      have H:=abc_delta_nat_bound n X hX3
      have H':((Nat.log 2 X.card+1:ℕ):ℝ)≤(3*n+1:ℕ):=by exact_mod_cast H
      push_cast at H'
      push_cast
      nlinarith [sq_nonneg (n:ℝ)]
    apply (le_div_iff₀ (by positivity)).2
    have H:((Nat.log 2 X.card+1:ℕ):ℝ)*δ^a≤1:=by
      have HH:=mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hδ.le a)
      change 3*((n+1:ℝ)^2*δ^a)<1 at h2
      nlinarith
    rw[show ν=δ^a*δ^a by dsimp[ν];rw[←Real.rpow_add hδ];congr 1 <;> ring]
    have HH:=mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hδ.le a)
    exact (by nlinarith only[HH] : δ^a*δ^a*((Nat.log 2 X.card+1:ℕ):ℝ)≤δ^a).trans (hLower j hj)
  have hSize:(A.card:ℝ)/abcTau τ J≤L^J*ν*B.card:=by
    have hBn:1≤(B.card:ℝ):=by exact_mod_cast hB.card_pos
    calc
      _≤δ^(-2:ℝ)/δ^a:=(div_le_div_of_nonneg_right hAc (abcTau_pos hτ0 J).le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (hLower J (by omega)))
      _=δ^(-2-a):=by rw[div_eq_mul_inv,←Real.rpow_neg hδ.le,←Real.rpow_add hδ];congr 1 <;> ring
      _≤δ^(-l*(J:ℝ)+2*a):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _=L^J*ν:=by dsimp[L,ν];rw[abc_delta_pow_nat,←Real.rpow_add hδ]
      _≤_:=by nlinarith only[mul_le_mul_of_nonneg_left hBn (show 0≤L^J*ν by positivity)]
  obtain ⟨A',hAs,B',hBs,hAl,hBl,hS⟩:=abc_asym_bsg A B hA hB R hR
    (show 0<δ^ξ by positivity) (show 0<δ^(-ξ) by positivity)
    (hτeq.symm ▸ hτ1) hν hν1 hL hDense hSmall J hJpos (by rw[hτeq];exact hlog) (by rw[hτeq];exact hSize)
  rw[hτeq] at hAl hS
  refine ⟨A',hAs,B',hBs,?_,?_,?_⟩
  · have H:2*δ^ζ≤δ^a:=by
      change 2*δ^(ζ-a)<1 at h3
      rw[show ζ=ζ-a+a by ring,Real.rpow_add hδ]
      nlinarith only[mul_le_mul_of_nonneg_right h3.le (Real.rpow_nonneg hδ.le a)]
    have HH:δ^ζ≤abcTau τ J/2:=by linarith only[H,hLower J (by omega)]
    exact (by nlinarith only[mul_le_mul_of_nonneg_right HH (show 0≤(A.card:ℝ) by positivity)] : δ^ζ*(A.card:ℝ)≤abcTau τ J*(A.card:ℝ)/2).trans hAl
  · have hPow:(ν/2)^J*(ν^2/4)=δ^((2*(J:ℝ)+4)*a)/2^(J+2):=by
      dsimp[ν];rw[div_pow,abc_delta_pow_nat,abc_delta_pow_nat,pow_succ,pow_succ,←mul_div_mul_comm,←Real.rpow_add hδ]
      congr 1 <;> ring
    rw[hPow] at hBl
    have H:δ^ζ≤δ^((2*(J:ℝ)+4)*a)/(2:ℝ)^(J+2):=by
      apply (le_div_iff₀ (by positivity)).2
      rw[show ζ=ζ-(2*(J:ℝ)+4)*a+(2*(J:ℝ)+4)*a by ring,Real.rpow_add hδ]
      exact (by nlinarith only[mul_le_mul_of_nonneg_right h4.le (Real.rpow_nonneg hδ.le ((2*(J:ℝ)+4)*a))])
    exact (mul_le_mul_of_nonneg_right H (by positivity)).trans hBl
  · have hR:8*(65536*L^3/ν^10)^3*(256/ν^4)^2/(abcTau τ J*ν^2)≤
        (8*(65536:ℝ)^3*256^2)*δ^(-(9*l+81*a)):=by
      calc
        _≤8*(65536*L^3/ν^10)^3*(256/ν^4)^2/(δ^a*ν^2):=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right (hLower J (by omega)) (sq_nonneg _))
        _=_:=by
          dsimp[L,ν]
          simp only[div_pow,mul_pow,←pow_mul,abc_delta_pow_nat,Nat.cast_ofNat,div_eq_mul_inv,←Real.rpow_neg hδ.le]
          ring_nf
          rw[←Real.rpow_neg hδ.le,←Real.rpow_neg hδ.le]
          rw[←Real.rpow_natCast,←Real.rpow_mul hδ.le,←Real.rpow_natCast,←Real.rpow_mul hδ.le]
          norm_num
          rw[←Real.rpow_add hδ,←Real.rpow_add hδ]
          have he:δ^(-(l*9)-a*80+a*0-a)=δ^(-(9*l+81*a)):=by congr 1;ring
          ring_nf at he ⊢
    have hFinal:(8*(65536:ℝ)^3*256^2)*δ^(-(9*l+81*a))≤δ^(-ζ):=by
      have hh:δ^(-(9*l+81*a))=δ^(-ζ)*δ^(ζ-(9*l+81*a)):=by rw[←Real.rpow_add hδ];congr 1 <;> ring
      rw[hh]
      nlinarith only[mul_le_mul_of_nonneg_left h5.le (Real.rpow_nonneg hδ.le (-ζ))]
    exact hS.trans (mul_le_mul_of_nonneg_right (hR.trans hFinal) (by positivity))
end
end R532.OS29
