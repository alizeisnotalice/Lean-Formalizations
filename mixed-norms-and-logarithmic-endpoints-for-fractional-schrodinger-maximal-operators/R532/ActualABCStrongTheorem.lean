module
public import R532.ActualABCStrongScalar
@[expose] public section
namespace R532.OS29
open Finset Set Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- OS23 Theorem 1.7, actual finite positive-direction grid form. In
contrast to weak ABC, every dense subset of the original A×B is
covered simultaneously by the selected direction. -/
theorem abc_strong_asymmetric {α β γ:ℝ}
    (hβ:0 < β)(hβα:β ≤ α)(hα:α < 1)(hγ:0 < γ)(hγ1:γ ≤ 1)(hSum:α < β+γ):
    ∃χ:ℝ,0 < χ ∧ χ ≤ 1/2 ∧ ∃n₀:ℕ,∀n≥n₀,
      ∀A:Finset ℝ,A.Nonempty→(A.card:ℝ) ≤ (delta n)^(-α)→
      (∀a∈A,∀b∈A,a≠b→delta n  ≤  |a-b|)→
      ∀X Y:Finset ℤ,X.Nonempty→Y.Nonempty→
      (∀x∈X,delta n*(x:ℝ)∈Icc (0:ℝ) 1)→
      (∀y∈Y,delta n*(y:ℝ)∈Icc (1:ℝ) 2)→
      abcSlopeNC (delta n) β ((delta n)^(-χ)) X (fun x:ℤ=>delta n*(x:ℝ))→
      abcSlopeNC (delta n) γ ((delta n)^(-χ)) Y (fun y:ℤ=>delta n*(y:ℝ))→
      ∃c∈abcPhysical (delta n) Y,∀G:Finset (ℝ×ℝ),G⊆A×ˢabcPhysical (delta n) X→
        (delta n)^χ*(A.card:ℝ)*(abcPhysical (delta n) X).card ≤ G.card→
        (delta n)^(-χ)*A.card  <  spN (delta n) (G.image (fun p=>p.1+c*p.2)):=by
  obtain ⟨σ,hασ,hσ⟩:=exists_between (lt_min hα hSum)
  have hσ1:σ < 1:=hσ.trans_le (min_le_left _ _)
  have hσsum:σ < β+γ:=hσ.trans_le (min_le_right _ _)
  have hβ1:β ≤ 1:=hβα.trans hα.le
  have hmin:min β γ < σ:=(min_le_left β γ).trans_lt (hβα.trans_lt hασ)
  obtain ⟨P,C,hP,hC,hNear⟩:=abc_nearFull_finite_of_pointwise hβ hβ1 hγ hγ1 hmin hσ1 hσsum (by linarith)
    (fun v hv=>actual_OSW_weak ((lt_min hβ hγ).trans_le hv.1) (hv.2.trans_lt hσ1) (hv.2.trans_lt hσsum) (by linarith))
  let ζ:ℝ:=(σ-α)/(2*(64+28*P))
  have hζ:0 < ζ:=by dsimp[ζ];positivity
  have hζhalf:ζ ≤ 1/2:=by
    dsimp[ζ];apply (div_le_iff₀ (by positivity:0 < 2*(64+28*P))).2
    linarith
  have hη:0 < σ-α-(64+28*P)*ζ:=by
    have H:(64+28*P)*ζ=(σ-α)/2:=by dsimp[ζ];field_simp [show (64+28*P)≠0 by positivity]
    linarith
  obtain ⟨χ,hχ,hχζ,Nb,hBSG⟩:=abc_asym_bsg_dilated hζ (by linarith)
  let w:=7*ζ
  have hw:0 < w:=by dsimp[w];positivity
  have hχw:χ ≤ w:=by dsimp[w];linarith
  let C₁:ℝ:=16*4^β*4^γ
  have H1:=abc_delta_const_small (a:=2*w) (C:=C₁) (e:=1) (by positivity) zero_lt_one
  have H2:=abc_delta_const_small (a:=4*w) (C:=(8:ℝ)/3) (e:=1) (by positivity) zero_lt_one
  have H3:=abc_delta_const_small (a:=w) (C:=2*C) (e:=1) hw zero_lt_one
  have H4:=abc_delta_const_small (a:=ζ) (C:=16384) (e:=1) hζ zero_lt_one
  have H5:=abc_delta_const_small (a:=2*w) (C:=2) (e:=1) (by positivity) zero_lt_one
  have H6:=abc_poly_delta_const_small (a:=σ-α-(64+28*P)*ζ) (C:=1344*256*8*8192^2*32^σ) (e:=1) hη zero_lt_one
  obtain ⟨n₀,hN⟩:=eventually_atTop.mp (H1.and (H2.and (H3.and (H4.and (H5.and H6)))))
  refine ⟨χ,hχ,hχζ.trans hζhalf,max 1 (max n₀ Nb),?_⟩
  intro n hn A hA hAc hSep X Y hX hY hXb hYb hf hg
  have hnN:n₀ ≤ n:=by omega
  have hnB:Nb ≤ n:=by omega
  have hn1:1 ≤ n:=by omega
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hN n hnN
  let d:=delta n
  let K:=d^(-w)
  let L:=d^(-4*w)
  let ε:=d^(3*w)
  let q:=d^(2*w)
  have hd:0 < d:=delta_pos n
  have hd1:d ≤ 1:=delta_le_one n
  have hK0:0 < K:=by dsimp[K];positivity
  have hK1:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hL0:0 < L:=by dsimp[L];positivity
  have hε0:0 < ε:=by dsimp[ε];positivity
  have hq0:0 < q:=by dsimp[q];positivity
  have hqSmall:q ≤ 1/2:=by change 2*q < 1 at h5;linarith
  have hL_inv:L*(d^(4*w))=1:=by dsimp[L];rw[←Real.rpow_add hd,show -4*w+4*w=0 by ring,Real.rpow_zero]
  have hLsep:(8:ℝ)/3 ≤ L:=by
    change (8:ℝ)/3*d^(4*w) < 1 at h2
    exact le_of_mul_le_mul_right (h2.le.trans_eq hL_inv.symm) (Real.rpow_pos_of_pos hd _)
  have hL2:2 ≤ L:=by linarith
  have hCbound:16*(K*4^β)*(K*4^γ) ≤ L:=by
    have hmul:16*(K*4^β)*(K*4^γ)*d^(4*w)=C₁*d^(2*w):=by
      dsimp[K,C₁]
      calc
        _=16*4^β*4^γ*(d^(-w)*d^(-w)*d^(4*w)):=by ring
        _=_:=by rw[←Real.rpow_add hd,←Real.rpow_add hd,show -w + -w+4*w=2*w by ring]
    exact le_of_mul_le_mul_right (hmul.le.trans (h1.le.trans_eq hL_inv.symm)) (Real.rpow_pos_of_pos hd _)
  have hεL:1/ε ≤ L:=by
    rw[one_div,show ε=d^(3*w) from rfl,←Real.rpow_neg hd.le]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have hCe:2*C*ε ≤ q:=by
    have he:ε=d^w*q:=by dsimp[ε,q];rw[←Real.rpow_add hd,show w+2*w=3*w by ring]
    rw[he,show 2*C*(d^w*q)=(2*C*d^w)*q by ring]
    change 2*C*d^w < 1 at h3
    exact (mul_le_mul_of_nonneg_right h3.le hq0.le).trans_eq (one_mul _)
  have hCe4:C*ε ≤ 1/4:=by linarith
  have hf':abcSlopeNC d β K X (fun x=>d*(x:ℝ)):=by
    intro x r hr
    refine (hf x r hr).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd1 (neg_le_neg hχw)) (Real.rpow_nonneg (hd.le.trans hr) β)) (by positivity)
  have hg':abcSlopeNC d γ K Y (fun y=>d*(y:ℝ)):=by
    intro x r hr
    refine (hg x r hr).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd1 (neg_le_neg hχw)) (Real.rpow_nonneg (hd.le.trans hr) γ)) (by positivity)
  obtain ⟨S,hS,hSM,hSN⟩:=hNear hd hd1 hK1 hK1 hL2 hε0 hCbound hεL hLsep hCe4 X Y hX hY hXb hYb hf' hg'
  have hMiss:((((Y×ˢY)×ˢ(X×ˢX))\S).card:ℝ) ≤ q*(((Y×ˢY)×ˢ(X×ˢX)).card:ℝ):=
    hSM.trans (mul_le_mul_of_nonneg_right hCe (Nat.cast_nonneg _))
  let p:=d^ζ
  let k:=d^(-ζ)
  let θ:=p^8/(512*k)
  have hθ:θ=d^(9*ζ)/512:=by
    change (delta n^ζ)^8/(512*d^(-ζ))=d^(9*ζ)/512
    rw[abc_delta_pow_nat,div_eq_mul_inv,mul_inv,←Real.rpow_neg hd.le,neg_neg]
    change d^(ζ*8)*((512:ℝ)⁻¹*d^ζ)=_
    rw[show d^(ζ*8)*((512:ℝ)⁻¹*d^ζ)=(d^(ζ*8)*d^ζ)/512 by ring,←Real.rpow_add hd]
    congr 1  <;> ring
  have hqθ:2*q/θ ≤ p^4/16:=by
    rw[hθ]
    change 2*d^(2*(7*ζ))/(d^(9*ζ)/512) ≤ (delta n^ζ)^4/16
    rw[abc_delta_pow_nat,div_eq_mul_inv,div_eq_mul_inv,mul_inv,←Real.rpow_neg hd.le,inv_inv]
    change 2*d^(2*(7*ζ))*(d^(-(9*ζ))*512) ≤ d^(ζ*4)/16
    rw[show 2*d^(2*(7*ζ))*(d^(-(9*ζ))*512)=1024*(d^(2*(7*ζ))*d^(-(9*ζ))) by ring,←Real.rpow_add hd,show 2*(7*ζ)+ -(9*ζ)=ζ+ζ*4 by ring,Real.rpow_add hd]
    have HH:=mul_le_mul_of_nonneg_right h4.le (Real.rpow_nonneg hd.le (ζ*4))
    nlinarith only[HH]
  have hGap:=abc_strong_scalar_gap n (show 0 ≤ (A.card:ℝ) by positivity) hAc
    (show 0 < (X.card:ℝ)*Y.card by exact mul_pos (by exact_mod_cast hX.card_pos) (by exact_mod_cast hY.card_pos)) h6
  have hgL:L=d^(-28*ζ):=by dsimp[L,w];congr 1;ring
  have hgK:K=d^(-7*ζ):=by dsimp[K,w];congr 1;ring
  have hgq:q=d^(14*ζ):=by dsimp[q,w];congr 1;ring
  obtain ⟨c,hc,hNo⟩:=abc_strong_of_radial_slopes n (by linarith) hσsum.le
    (show 1 ≤ 8*L^P by have H:=Real.one_le_rpow (show 1 ≤ L by linarith) (show 0 ≤ P by linarith);nlinarith)
    hK0.le hK0.le hq0 (show 0 < p by dsimp[p];positivity) (show 0 < k by dsimp[k];positivity)
    (show θ=p^8/(512*k) from rfl) hqθ A hA hSep X Y hX hY hXb hYb hf' hg' S hS hMiss hSN
    (by rw[hgL,hgK,hgq];exact hGap)
  refine ⟨c,hc,?_⟩
  intro G hG hGc
  by_contra hFail
  have hFail':spN d (G.image (fun p=>p.1+c*p.2)) ≤ d^(-χ)*A.card:=le_of_not_gt hFail
  have hc1:1 ≤ c:=by
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hc
    exact (hYb y hy).1
  have hAm:(A.card:ℝ) ≤ d^(-2:ℝ):=hAc.trans (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith))
  have hXm:((abcPhysical d X).card:ℝ) ≤ d^(-2:ℝ):=by rw[abcPhysical_card hd];exact abcPhysical_card_le_delta2 n hn1 X hXb
  obtain ⟨A',hAs,B',hBs,hAl,hBl,hSm⟩:=hBSG n hnB A (abcPhysical d X) hA (hX.image _) hAm hXm hSep (abcPhysical_sep hd X) c hc1 G hG hGc hFail'
  exact hNo ⟨A',hAs,B',hBs,hAl,hBl,hSm⟩
end
end R532.OS29
