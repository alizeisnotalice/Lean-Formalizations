module
public import R532.ActualABCSignedGraph
@[expose] public section
namespace R532.OS29
open Finset Set Filter
open scoped Classical BigOperators Topology Pointwise
noncomputable section
set_option maxHeartbeats 1800000

/-- Actual OS23 strong ABC for signed grid directions in [-1,1], including
arbitrarily small directions in the input. The sign/scale selection, actual
density and compressed projection error are all derived from finite inputs. -/
theorem abc_strong_signed {α β γ:ℝ}
    (hβ:0 < β)(hβα:β ≤ α)(hα:α < 1)(hγ:0 < γ)(hγ1:γ ≤ 1)(hSum:α < β+γ):
    ∃χ:ℝ,0 < χ ∧ χ ≤ 1/2 ∧ ∃n₀:ℕ,∀n≥n₀,
      ∀A:Finset ℝ,A.Nonempty→(A.card:ℝ) ≤ (delta n)^(-α)→
      (∀a∈A,∀b∈A,a≠b→delta n ≤ |a-b|)→
      ∀X Y:Finset ℤ,X.Nonempty→Y.Nonempty→
      (∀x∈X,delta n*(x:ℝ)∈Icc (0:ℝ) 1)→
      (∀y∈Y,|delta n*(y:ℝ)| ≤ 1)→
      abcSlopeNC (delta n) β ((delta n)^(-χ)) X (fun x:ℤ=>delta n*(x:ℝ))→
      abcSlopeNC (delta n) γ ((delta n)^(-χ)) Y (fun y:ℤ=>delta n*(y:ℝ))→
      ∃c∈abcPhysical (delta n) Y,∀G:Finset (ℝ×ℝ),G⊆A×ˢabcPhysical (delta n) X→
        (delta n)^χ*(A.card:ℝ)*(abcPhysical (delta n) X).card ≤ G.card→
        (delta n)^(-χ)*A.card < spN (delta n) (G.image (fun p=>p.1+c*p.2)):=by
  obtain ⟨η,hη,hηhalf,N,hABC⟩:=abc_strong_asymmetric hβ hβα hα hγ hγ1 hSum
  let a:=η/16
  let χ:=min a (a*γ/2)
  have ha:0 < a:=by dsimp[a];positivity
  have ha1:a ≤ 1:=by dsimp[a];linarith
  have hχ:0 < χ:=lt_min ha (by positivity)
  have hχa:χ ≤ a:=min_le_left _ _
  have hχγ:χ ≤ a*γ/2:=min_le_right _ _
  have he1:0 < a*γ-χ:=by nlinarith only[hχγ,mul_pos ha hγ]
  have he2:0 < η-χ-2*a:=by dsimp[a] at *;linarith
  have he3:0 < η-χ:=by dsimp[a] at *;linarith
  have H1:=abc_delta_const_small (a:=a*γ-χ) (C:=2) (e:=1) he1 zero_lt_one
  have H2:=abc_delta_const_small (a:=η-χ-2*a) (C:=8) (e:=1) he2 zero_lt_one
  have H3:=abc_poly_delta_const_small (a:=η-χ) (C:=4) (e:=1) he3 zero_lt_one
  have H4:=abc_delta_const_small (a:=η-χ) (C:=9) (e:=1) he3 zero_lt_one
  have H5:=abc_delta_const_small (a:=η-χ-a) (C:=2) (e:=1) (by linarith) zero_lt_one
  obtain ⟨M,hM⟩:=eventually_atTop.mp (H1.and (H2.and (H3.and (H4.and H5))))
  refine ⟨χ,hχ,by dsimp[a] at hχa;linarith,max N M,?_⟩
  intro n hn A hA hAc hSep X Y hX hY hXb hYb hf hg
  obtain ⟨h1,h2,h3,h4,h5⟩:=hM n (le_trans (le_max_right _ _) hn)
  let δ:=delta n
  have hd:0 < δ:=delta_pos n
  have hd1:δ ≤ 1:=delta_le_one n
  let H:=δ^(-χ)
  have hH:0 < H:=by dsimp[H];positivity
  have hSmall:H*δ^(a*γ) ≤ 1/2:=by
    dsimp[H];rw[←Real.rpow_add hd,show -χ+a*γ=a*γ-χ by ring];linarith only[h1]
  obtain ⟨Y',hYs,s,m,hs,hm,hmB,hYc,hY'⟩:=abc_signed_band n Y hY ha ha1 hγ hYb hg hSmall
  let X₁:=X.image (abcCompressIndex n s m)
  let Y₁:=Y'.image (fun y:ℤ=>m*s*y)
  have hY'ne:Y'.Nonempty:=Finset.card_pos.mp (by
    have hp:0 < (Y.card:ℝ):=by exact_mod_cast hY.card_pos
    exact_mod_cast ((show 0 < (Y.card:ℝ)/(4*(n+1:ℝ)) by positivity).trans_le hYc))
  have hXm:∀x∈X₁,δ*(x:ℝ)∈Icc (0:ℝ) 1:=by
    intro z hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact abcCompress_range n hm (hXb x hx)
  have hYm:∀y∈Y₁,δ*(y:ℝ)∈Icc (1:ℝ) 2:=by
    intro z hz;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz;exact hY' y hy
  have hmR:0 < (m:ℝ):=by exact_mod_cast hm
  have hm1:1 ≤ (m:ℝ):=by exact_mod_cast Int.add_one_le_of_lt hm
  have hβ1:β ≤ 1:=hβα.trans hα.le
  have hNCB:abcSlopeNC δ β (δ^(-η)) X₁ (fun x=>δ*(x:ℝ)):=by
    have hNC:=abcCompress_nc n hm hs X hβ.le hH.le hf
    have hP:(2*(m:ℝ))^β ≤ 2*(m:ℝ):=by
      have HH:=Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2*(m:ℝ) by linarith) hβ1
      simpa using HH
    have hM2:(m:ℝ)^2 ≤ (2*δ^(-a))^2:=pow_le_pow_left₀ hmR.le hmB 2
    have hCoeff:H*(m:ℝ)*(2*m:ℝ)^β ≤ δ^(-η):=by
      calc
        _ ≤ H*(m:ℝ)*(2*m):=mul_le_mul_of_nonneg_left hP (by positivity)
        _ ≤ H*2*(2*δ^(-a))^2:=by nlinarith only[mul_le_mul_of_nonneg_left hM2 (show 0 ≤ 2*H by positivity)]
        _=8*δ^(-χ-2*a):=by
          dsimp[H];rw[mul_pow,abc_delta_pow_nat]
          norm_num only[Nat.cast_ofNat]
          change δ^(-χ)*2*(4*δ^(-a*2))=_
          rw[show δ^(-χ)*2*(4*δ^(-a*2))=8*(δ^(-χ)*δ^(-a*2)) by ring,←Real.rpow_add hd]
          congr 1;congr 1;ring
        _ ≤ δ^(-η):=by
          rw[show -χ-2*a= -η+(η-χ-2*a) by ring,Real.rpow_add hd]
          nlinarith only[mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg hd.le (-η))]
    intro u r hr
    exact (hNC u r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg (hd.le.trans hr) β)) (by positivity))
  have hNCC:abcSlopeNC δ γ (δ^(-η)) Y₁ (fun y=>δ*(y:ℝ)):=by
    have hNC:=abc_normalDirection_nc n hm hs Y Y' hYs hYc hγ.le hH.le hg
    have hCoeff:4*(n+1:ℝ)*H ≤ δ^(-η):=by
      have HH:4*(n+1:ℝ)*δ^(η-χ) ≤ 1:=by
        have hNo: (n+1:ℝ) ≤ (n+1:ℝ)^2:=by nlinarith
        have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNo (by norm_num:0 ≤ (4:ℝ))) (Real.rpow_nonneg hd.le (η-χ))
        nlinarith only[H,h3]
      have he:4*(n+1:ℝ)*H=4*(n+1:ℝ)*δ^(η-χ)*δ^(-η):=by
        dsimp[H]
        conv_rhs => rw[mul_assoc,←Real.rpow_add hd,show η-χ+ -η= -χ by ring]
      rw[he]
      exact (mul_le_mul_of_nonneg_right HH (Real.rpow_nonneg hd.le (-η))).trans_eq (one_mul _)
    intro u r hr
    exact (hNC u r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg (hd.le.trans hr) γ)) (by positivity))
  obtain ⟨c',hc',hC⟩:=hABC n (le_trans (le_max_left _ _) hn) A hA hAc hSep X₁ Y₁
    (hX.image _) (hY'ne.image _) hXm hYm hNCB hNCC
  obtain ⟨v,hv,hvEq⟩:=Finset.mem_image.mp hc'
  obtain ⟨y,hy,hyEq⟩:=Finset.mem_image.mp hv
  have hcEq:c'=δ*(m*s*y:ℤ):=by rw[←hvEq,←hyEq]
  let c:=δ*(y:ℝ)
  refine ⟨c,Finset.mem_image_of_mem _ (hYs hy),?_⟩
  intro G hG hGd
  by_contra hNo
  have hGsmall:spN δ (G.image (fun p=>p.1+c*p.2)) ≤ H*A.card:=le_of_not_gt hNo
  let G':=G.image (fun p:ℝ×ℝ=>(p.1,abcCompressReal n s m p.2))
  obtain ⟨hSub,hCard⟩:=abcCompressGraph_dense n hm A X G hG
  have hSub':G'⊆A×ˢabcPhysical δ X₁:=hSub
  have hCard':(G.card:ℝ) ≤ (m:ℝ)*G'.card:=hCard
  have hXcard:((abcPhysical δ X₁).card:ℝ) ≤ (abcPhysical δ X).card:=by
    rw[abcPhysical_card hd,abcPhysical_card hd]
    exact_mod_cast (show X₁.card ≤ X.card from Finset.card_image_le)
  have hScale:(m:ℝ)*δ^η ≤ δ^χ:=by
    calc
      _ ≤ (2*δ^(-a))*δ^η:=mul_le_mul_of_nonneg_right hmB (by positivity)
      _=2*δ^(η-χ-a)*δ^χ:=by rw[mul_assoc,←Real.rpow_add hd,mul_assoc,←Real.rpow_add hd];congr 1;congr 1;ring
      _ ≤ _:=by nlinarith only[mul_le_mul_of_nonneg_right h5.le (Real.rpow_nonneg hd.le χ)]
  have hDense:δ^η*(A.card:ℝ)*(abcPhysical δ X₁).card ≤ G'.card:=by
    apply le_of_mul_le_mul_left _ hmR
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale (show 0 ≤ (A.card:ℝ) by positivity)) (show 0 ≤ ((abcPhysical δ X₁).card:ℝ) by positivity)
    have H':=mul_le_mul_of_nonneg_left hXcard (show 0 ≤ δ^χ*(A.card:ℝ) by positivity)
    nlinarith only[H,H',hCard',hGd]
  have hProj:=abcCompressGraph_projection n hm hs (hY' y hy) A X G hG
  have hProj':spN δ (G'.image (fun p=>p.1+c'*p.2)) ≤ 9*spN δ (G.image (fun p=>p.1+c*p.2)):=by rw[hcEq];exact hProj
  have hCoeff:9*H ≤ δ^(-η):=by
    dsimp[H]
    rw[show -χ= -η+(η-χ) by ring,Real.rpow_add hd]
    nlinarith only[mul_le_mul_of_nonneg_right h4.le (Real.rpow_nonneg hd.le (-η))]
  have hBound:spN δ (G'.image (fun p=>p.1+c'*p.2))≤δ^(-η)*A.card:=by
    calc
      _≤9*spN δ (G.image (fun p=>p.1+c*p.2)):=hProj'
      _≤9*(H*A.card):=mul_le_mul_of_nonneg_left hGsmall (by norm_num)
      _≤_:=by nlinarith only[mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ (A.card:ℝ) by positivity)]
  exact (not_lt_of_ge hBound) (hC G' hSub' hDense)
end
end R532.OS29
