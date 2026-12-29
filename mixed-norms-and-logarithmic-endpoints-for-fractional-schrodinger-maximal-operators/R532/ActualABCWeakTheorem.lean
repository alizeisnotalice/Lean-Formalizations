module
public import R532.ActualABCAsymptotic

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology Pointwise
noncomputable section
set_option maxHeartbeats 1800000

theorem abc_scalar_gap {d α σ χ p K L q a M N:ℝ}(hd:0<d)
    (hK:K=d^(-χ))(hL:L=d^(-4*χ))(hq:q=d^(2*χ))
    (ha:0≤a)(haU:a≤d^(-α))(hM:0<M)(hN:0≤N)
    (hSmall:688128*32^σ*N*d^(σ-α-(8+4*p)*χ)<1):
    1344*K^2*a*d^σ*(N*(8*L^p)*(K*K)*32^σ*M^2/q)<(M/(8*K))^2:=by
  have hK0:0<K:=by rw[hK];positivity
  have hL0:0<L:=by rw[hL];positivity
  have hq0:0<q:=by rw[hq];positivity
  let W:=1344*K^2*a*d^σ*(N*(8*L^p)*(K*K)*32^σ/q)
  have hW:W*(64*K^2)<1:=by
    have hPos:0≤1344*K^2*d^σ*(N*(8*L^p)*(K*K)*32^σ/q)*(64*K^2):=by positivity
    have hUpper:W*(64*K^2)≤1344*K^2*d^(-α)*d^σ*(N*(8*L^p)*(K*K)*32^σ/q)*(64*K^2):=by
      have H:=mul_le_mul_of_nonneg_right haU hPos
      dsimp[W]
      nlinarith only [H]
    have hEval:1344*K^2*d^(-α)*d^σ*(N*(8*L^p)*(K*K)*32^σ/q)*(64*K^2)
        =688128*32^σ*N*d^(σ-α-(8+4*p)*χ):=by
      rw [hK,hL,hq,←Real.rpow_mul hd.le]
      have he:(d^(-χ))^2=d^(-2*χ):=by
        rw [←Real.rpow_natCast,←Real.rpow_mul hd.le]
        congr 1
        ring
      rw [he]
      rw [div_eq_mul_inv,←Real.rpow_neg hd.le]
      calc
        _=688128*32^σ*N*(d^(-2*χ)*d^(-α)*d^σ*d^((-4*χ)*p)*d^(-χ)*d^(-χ)*d^(-(2*χ))*d^(-2*χ)):=by ring
        _=_:=by
          simp only [←Real.rpow_add hd]
          congr 1
          congr 1
          ring
    exact hUpper.trans_lt (hEval ▸ hSmall)
  have hFinal : W*M^2<M^2/(64*K^2):=by
    apply (lt_div_iff₀ (by positivity : 0<64*K^2)).2
    have H:=mul_lt_mul_of_pos_right hW (sq_pos_of_pos hM)
    nlinarith only [H]
  calc
    _=W*M^2:=by dsimp[W];ring
    _<_:=hFinal.trans_eq (by ring)

/-- Weak asymmetric ABC projection with strict β+γ>α. The sole theorem
premise hPoint is the true OSW weak tube gain at the indicated compact
range; all radial iteration, actual smearing, finite selection and
strict asymptotic losses are explicit. No balanced A7 substitution. -/
theorem abc_weak_asymmetric_of_pointwise {α β γ σ:ℝ}
    (hβ:0<β)(hβα:β≤α)(hα:α<1)(hγ:0<γ)(hγ1:γ≤1)
    (hασ:α<σ)(hσ1:σ<1)(hσsum:σ<β+γ)
    (hPoint:∀v∈Icc (min β γ) σ,OSWWeakConclusion v (β+γ)):
    ∃χ:ℝ,0<χ ∧ χ≤1/2 ∧ ∃n₀:ℕ,∀n≥n₀,
      ∀A:Finset ℝ,A.Nonempty→(A.card:ℝ)≤(delta n)^(-α)→
      (∀a∈A,∀b∈A,a≠b→delta n≤|a-b|)→
      ∀X Y:Finset ℤ,X.Nonempty→Y.Nonempty→
      (∀x∈X,delta n*(x:ℝ)∈Icc (0:ℝ) 1)→
      (∀y∈Y,delta n*(y:ℝ)∈Icc (1:ℝ) 2)→
      abcSlopeNC (delta n) β ((delta n)^(-χ)) X (fun x:ℤ=>delta n*(x:ℝ))→
      abcSlopeNC (delta n) γ ((delta n)^(-χ)) Y (fun y:ℤ=>delta n*(y:ℝ))→
      ∃c∈abcPhysical (delta n) Y,(delta n)^(-χ)*A.card<spN (delta n) (A+abcDil c (abcPhysical (delta n) X)):=by
  have hβ1:β≤1:=hβα.trans hα.le
  have hmin:min β γ<σ:=(min_le_left β γ).trans_lt (hβα.trans_lt hασ)
  obtain ⟨p,C,hp,hC,hNear⟩:=abc_nearFull_finite_of_pointwise hβ hβ1 hγ hγ1 hmin hσ1 hσsum (by linarith) hPoint
  let χ:ℝ:=(σ-α)/(2*(8+4*p))
  have hχ:0<χ:=by dsimp[χ];positivity
  have hχhalf:χ≤1/2:=by
    dsimp[χ];apply (div_le_iff₀ (by positivity : 0<2*(8+4*p))).2
    linarith
  have hη:0<σ-α-(8+4*p)*χ:=by
    have H:(8+4*p)*χ=(σ-α)/2:=by dsimp[χ];field_simp [show (8+4*p)≠0 by positivity]
    linarith
  let C₁:ℝ:=16*4^β*4^γ
  have hC₁:0<C₁:=by dsimp[C₁];positivity
  have H1:=abc_delta_const_small (a:=2*χ) (C:=C₁) (e:=1) (by positivity) zero_lt_one
  have H2:=abc_delta_const_small (a:=4*χ) (C:=(8:ℝ)/3) (e:=1) (by positivity) zero_lt_one
  have H3:=abc_delta_const_small (a:=χ) (C:=2*C) (e:=1) hχ zero_lt_one
  have H4:=abc_delta_const_small (a:=χ) (C:=16) (e:=1) hχ zero_lt_one
  have H5:=abc_delta_const_small (a:=2*χ) (C:=2) (e:=1) (by positivity) zero_lt_one
  have H6:=abc_poly_delta_const_small (a:=σ-α-(8+4*p)*χ) (C:=688128*32^σ) (e:=1) hη zero_lt_one
  obtain ⟨n₀,hN⟩:=eventually_atTop.mp (H1.and (H2.and (H3.and (H4.and (H5.and H6)))))
  refine ⟨χ,hχ,hχhalf,n₀,?_⟩
  intro n hn A hA hAc hSep X Y hX hY hXb hYb hf hg
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hN n hn
  let d:=delta n
  let K:=d^(-χ)
  let L:=d^(-4*χ)
  let ε:=d^(3*χ)
  let q:=d^(2*χ)
  have hd:=delta_pos n
  have hd1:=delta_le_one n
  have hK0:0<K:=by dsimp[K];positivity
  have hK1:1≤K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hL0:0<L:=by dsimp[L];positivity
  have hε0:0<ε:=by dsimp[ε];positivity
  have hq0:0<q:=by dsimp[q];positivity
  have hqSmall:q≤1/2:=by change 2*q<1 at h5;linarith
  have hL_inv:L*(d^(4*χ))=1:=by dsimp[L];rw [←Real.rpow_add hd,show -4*χ+4*χ=0 by ring,Real.rpow_zero]
  have hK_inv:K*(d^χ)=1:=by dsimp[K];rw[←Real.rpow_add hd,neg_add_cancel,Real.rpow_zero]
  have hq_inv:q*(K*K)=1:=by
    dsimp[q,K]
    rw [←Real.rpow_add hd,←Real.rpow_add hd,show 2*χ+ (-χ+ -χ)=0 by ring,Real.rpow_zero]
  have hLsep:(8:ℝ)/3≤L:=by
    change (8:ℝ)/3*d^(4*χ)<1 at h2
    exact le_of_mul_le_mul_right (h2.le.trans_eq hL_inv.symm) (Real.rpow_pos_of_pos hd _)
  have hL2:2≤L:=by linarith
  have hCbound:16*(K*4^β)*(K*4^γ)≤L:=by
    have hmul:16*(K*4^β)*(K*4^γ)*d^(4*χ)=C₁*d^(2*χ):=by
      dsimp[K,C₁]
      calc
        _=16*4^β*4^γ*(d^(-χ)*d^(-χ)*d^(4*χ)):=by ring
        _=_:=by rw[←Real.rpow_add hd,←Real.rpow_add hd,show -χ + -χ+4*χ=2*χ by ring]
    exact le_of_mul_le_mul_right (hmul.le.trans (h1.le.trans_eq hL_inv.symm)) (Real.rpow_pos_of_pos hd _)
  have hεL:1/ε≤L:=by
    rw [one_div,show ε=d^(3*χ) from rfl,←Real.rpow_neg hd.le]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have hCe:2*C*ε≤q:=by
    have he:ε=d^χ*q:=by dsimp[ε,q];rw[←Real.rpow_add hd,show χ+2*χ=3*χ by ring]
    rw [he,show 2*C*(d^χ*q)=(2*C*d^χ)*q by ring]
    change 2*C*d^χ<1 at h3
    exact (mul_le_mul_of_nonneg_right h3.le hq0.le).trans_eq (one_mul _)
  have hCe4:C*ε≤1/4:=by linarith
  have hqK:2*q≤1/(8*K):=by
    apply (le_div_iff₀ (by positivity : 0<8*K)).2
    have he:2*q*(8*K)=16*d^χ:=by
      dsimp[q,K];rw [show 2*d^(2*χ)*(8*d^(-χ))=16*(d^(2*χ)*d^(-χ)) by ring,
        ←Real.rpow_add hd,show 2*χ+ -χ=χ by ring]
    rw[he]
    exact h4.le
  obtain ⟨S,hS,hSM,hSN⟩:=hNear hd hd1 hK1 hK1 hL2 hε0 hCbound hεL hLsep hCe4 X Y hX hY hXb hYb hf hg
  have hMiss:((((Y×ˢY)×ˢ(X×ˢX))\S).card:ℝ)≤q*(((Y×ˢY)×ˢ(X×ˢX)).card:ℝ):=
    hSM.trans (mul_le_mul_of_nonneg_right hCe (Nat.cast_nonneg _))
  have hGap:=abc_scalar_gap hd (show K=d^(-χ) from rfl) (show L=d^(-4*χ) from rfl) (show q=d^(2*χ) from rfl)
    (show 0≤(A.card:ℝ) by positivity) hAc
    (show 0<(X.card:ℝ)*Y.card by exact mul_pos (by exact_mod_cast hX.card_pos) (by exact_mod_cast hY.card_pos))
    (show 0≤(n+1:ℝ)^2 by positivity) (by simpa only [mul_assoc] using h6)
  exact abc_weak_of_radial_slopes n (by linarith) hσsum.le
    (show 1≤8*L^p by have H:=Real.one_le_rpow (show 1≤L by linarith) (show 0≤p by linarith);nlinarith)
    hK0.le hK0.le hq0 hK0 hqK A hA hSep X Y hX hY hXb hYb hf hg S hS hMiss hSN hGap

end
end R532.OS29
