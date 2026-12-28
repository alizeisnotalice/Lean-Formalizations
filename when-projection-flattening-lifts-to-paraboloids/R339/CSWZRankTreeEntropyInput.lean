module

public import R339.CSWZBSGChainReceiver
public import R339.CSWZGaussianQuadratic
public import R339.CSWZFiniteLawConvolution
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Analysis.Complex.ExponentialBounds
public import R339.ActualRetained

/-! ## R339.CSWZBSGAsymptotic -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped BigOperators Classical Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma dyScale_le_one (j:ℕ):dyScale j ≤ 1:=by unfold dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
lemma dyScale_pow_exp (j:ℕ)(b:ℝ):dyScale j^b=Real.exp (-(b*Real.log 2)*(j:ℝ)):=by
  rw [Real.rpow_def_of_pos (dyScale_pos _)]
  unfold dyScale
  rw [Real.log_pow,Real.log_inv]
  congr 1
  ring
lemma dyScale_linear_decay (d:ℕ){a:ℝ}(ha:0<a):
    Tendsto (fun j:ℕ=>2*(2*((d:ℝ)+1)*(j:ℝ)+1)*dyScale j^a) atTop (𝓝 0):=by
  have hLog:0<Real.log 2:=Real.log_pos (by norm_num)
  have h1: Tendsto (fun j:ℕ=>(j:ℝ)*Real.exp (-(a*Real.log 2)*(j:ℝ))) atTop (𝓝 0):=by
    simpa [Function.comp_def,Real.rpow_one] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (a*Real.log 2) (mul_pos ha hLog)).comp tendsto_natCast_atTop_atTop
  have h2: Tendsto (fun j:ℕ=>Real.exp (-(a*Real.log 2)*(j:ℝ))) atTop (𝓝 0):=by
    simpa only [←dyScale_pow_exp] using dyScale_pos_power_zero ha
  have H:= (h1.const_mul (4*((d:ℝ)+1))).add (h2.const_mul 2)
  convert H using 1
  · funext j
    rw [dyScale_pow_exp]
    ring
  · norm_num
lemma log_card_dyadic_bound {G:Type*}(X:Finset G)(d j:ℕ)
    (hX:(X.card:ℝ) ≤ dyScale j^(-((d:ℝ)+1))):
    Nat.log 2 (X.card^2)+1 ≤ 2*(d+1)*j+1:=by
  have he:dyScale j^(-((d:ℝ)+1))=((2:ℕ)^((d+1)*j):ℝ):=by
    rw [show (d:ℝ)+1=((d+1:ℕ):ℝ) by push_cast;ring,←dyScale_nat_rpow]
    push_cast
    rw [←pow_mul,Nat.mul_comm]
  have hX':X.card ≤ 2^((d+1)*j):=by rw [he] at hX;exact_mod_cast hX
  have hP:X.card^2 ≤ 2^(2*(d+1)*j):=by
    have H:=Nat.pow_le_pow_left hX' 2
    rwa [←pow_mul,show (d+1)*j*2=2*(d+1)*j by ring] at H
  by_cases h0:X.card=0
  · simp [h0]
  · have hlt:X.card^2<2^(2*(d+1)*j+1):=hP.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact Nat.succ_le_succ (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (pow_ne_zero _ h0) hlt))

/-- Actual asymmetric Balog–Szemerédi–Gowers from scratch over
arbitrary additive commutative groups, in the fixed-dyadic-scale
form used in CSWZ I Theorem 3.5 / Corollary 3.6. A and B have the
ambient finite polynomial cardinality bound; both plus and minus
estimates are proved on the same true subsets. -/
theorem asymmetric_BSG_dyadic (d:ℕ)(η:ℝ)(hη:0<η):
    ∃ζ:ℝ,0<ζ∧∃J0:ℕ,∀j≥J0,∀{G:Type*}[AddCommGroup G],∀A B:Finset G,
      A.Nonempty → B.Nonempty → (A.card:ℝ) ≤ dyScale j^(-(d:ℝ)) → (B.card:ℝ) ≤ dyScale j^(-(d:ℝ)) → 
      (dyScale j)^ζ*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B → 
      ∃A' ⊆ A,∃B' ⊆ B,(dyScale j)^η*(A.card:ℝ)*(B.card:ℝ) ≤ (A'.card:ℝ)*(B'.card:ℝ)∧
        ((A'+B').card:ℝ) ≤ (dyScale j)^(-η)*(A.card:ℝ)∧((A'-B').card:ℝ) ≤ (dyScale j)^(-η)*(A.card:ℝ):=by
  let b:=min (η/1000) (1/4)
  have hb:0<b:=lt_min (by linarith) (by norm_num)
  have hb1:b ≤ 1/4:=min_le_right _ _
  have hbη:b ≤ η/1000:=min_le_left _ _
  obtain ⟨n',hn'⟩:=exists_nat_gt (((d:ℝ)+1)/b)
  let n:=n'+1
  have hn:0<n:=Nat.succ_pos _
  have hnb:(d:ℝ)+1 ≤ b*(n:ℝ):=by
    have H:((d:ℝ)+1)/b<(n:ℝ):=hn'.trans_le (by unfold n;push_cast;linarith)
    exact (div_lt_iff₀ hb).mp H |>.le.trans_eq (mul_comm _ _)
  let e:=b/((n:ℝ)+1)
  have he:0<e:=by unfold e;positivity
  have heb:e ≤ b:=div_le_self hb.le (by linarith : 1≤(n:ℝ)+1)
  have hen:e*((n:ℝ)+1)=b:=by unfold e;field_simp
  have he1:e ≤ 1:=heb.trans (by linarith)
  let ζ:=e/(3:ℝ)^(n+1)
  have hζ:0<ζ:=by unfold ζ;positivity
  have hζE:ζ*(3:ℝ)^(n+1)=e:=by unfold ζ;field_simp
  have hSmall1:∀ᶠ j:ℕ in atTop,dyScale j^ζ<1/2:=(dyScale_pos_power_zero hζ).eventually (gt_mem_nhds (by norm_num:0<(1/2:ℝ)))
  have hSmall2:∀ᶠ j:ℕ in atTop,2*(2*((d:ℝ)+1)*(j:ℝ)+1)*dyScale j^e<1:=(dyScale_linear_decay d he).eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))
  have hSmall3:∀ᶠ j:ℕ in atTop,(2:ℝ)^105*dyScale j^(η/2)<1:=((dyScale_pos_power_zero (show 0<η/2 by linarith)).const_mul ((2:ℝ)^105)).eventually (gt_mem_nhds (by norm_num:(2:ℝ)^105*0<1))
  have hSmall4:∀ᶠ j:ℕ in atTop,dyScale j^(η/2)<1/16:=(dyScale_pos_power_zero (show 0<η/2 by linarith)).eventually (gt_mem_nhds (by norm_num:0<(1/16:ℝ)))
  obtain ⟨J0,hJ0⟩:=eventually_atTop.mp (hSmall1.and (hSmall2.and (hSmall3.and hSmall4)))
  refine ⟨ζ,hζ,J0,?_⟩
  intro j hj G _ A B hA hB hAc hBc hE
  let δ:=dyScale j
  let τ:=fun i:ℕ=>δ^(ζ*(3:ℝ)^i)
  let τmin:=δ^e
  let M:=δ^(-((d:ℝ)+1))
  let c:=δ^(2*e)
  let K:=δ^(-b)
  have hδ:0<δ:=dyScale_pos j
  have hδ1:δ ≤ 1:=dyScale_le_one j
  have hτmin:0<τmin:=Real.rpow_pos_of_pos hδ _
  have hτ:∀i,0<τ i:=fun _=>Real.rpow_pos_of_pos hδ _
  have hτlo:∀i ≤ n+1,τmin ≤ τ i:=by
    intro i hi
    have H:ζ*(3:ℝ)^i ≤ e:=by rw [←hζE];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hζ.le
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 H
  have hTsmall:∀i,τ i ≤ 1/2:=by
    intro i
    have H:ζ ≤ ζ*(3:ℝ)^i:=by exact le_mul_of_one_le_right hζ.le (one_le_pow₀ (by norm_num))
    exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 H).trans (hJ0 j hj).1.le
  have hStep:∀i,1 ≤ i → τ (i+1) ≤ (τ i)^2/2:=by
    intro i hi
    have heq:τ (i+1)=(τ i)^3:=by
      unfold τ
      rw [←Real.rpow_mul_natCast hδ.le]
      congr 1
      rw [pow_succ]
      ring
    rw [heq,pow_succ,show (τ i)^2/2=(τ i)^2*(1/2:ℝ) by ring]
    exact mul_le_mul_of_nonneg_left (hTsmall i) (sq_nonneg _)
  have hAcap:(A.card:ℝ) ≤ τmin*M:=by
    refine hAc.trans ?_
    unfold τmin M
    rw [←Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hBcap:(B.card:ℝ) ≤ M:=hBc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hc:0<c:=Real.rpow_pos_of_pos hδ _
  have hc1:c ≤ 1:=Real.rpow_le_one hδ.le hδ1 (by linarith)
  have hcBound:∀X:Finset G,(X.card:ℝ) ≤ M → c ≤ τmin/(2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)):=by
    intro X hX
    have H:=log_card_dyadic_bound X d j hX
    have H':((Nat.log 2 (X.card^2)+1:ℕ):ℝ) ≤ 2*((d:ℝ)+1)*(j:ℝ)+1:=by exact_mod_cast H
    apply (le_div_iff₀ (by positivity)).mpr
    have H2:2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)*δ^e ≤ 1:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H' (by norm_num)) hτmin.le).trans (hJ0 j hj).2.1.le
    unfold c τmin
    rw [show 2*e=e+e by ring,Real.rpow_add hδ]
    nlinarith [mul_le_mul_of_nonneg_right H2 hτmin.le]
  have hK:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hKM:M ≤ K^n:=by
    unfold M K
    rw [←Real.rpow_mul_natCast hδ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hE':2*τ 1*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B:=by
    refine le_trans ?_ hE
    have heq:τ 1=(δ^ζ)^3:=by unfold τ;rw [pow_one,←Real.rpow_mul_natCast hδ.le];congr 1 <;> ring
    have H:2*τ 1 ≤ δ^ζ:=by rw [heq];nlinarith [sq_nonneg (δ^ζ), (hJ0 j hj).1.le,Real.rpow_pos_of_pos hδ ζ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg _)) (sq_nonneg _)
  obtain ⟨A',hA',B',hB',hAL,hBL,hPlus,hMinus⟩:=asym_BSG_finite A B hA hB n hn τ hτmin hτ hτlo hStep hAcap hBcap hc hc1 hcBound hK hKM hE'
  let θ:ℝ:=c^2/(2*K)
  let q:ℝ:=c^n*θ/4
  let K':ℝ:=65536*θ^(-10:ℤ)
  change τmin/2*(A.card:ℝ) ≤ (A'.card:ℝ) at hAL
  change q*(B.card:ℝ) ≤ (B'.card:ℝ) at hBL
  change ((A'+B').card:ℝ) ≤ 2*K'^4/τmin*(A.card:ℝ) at hPlus
  change ((A'-B').card:ℝ) ≤ 2*K'^4/τmin*(A.card:ℝ) at hMinus
  have hθ:θ=δ^(4*e+b)/2:=by
    unfold θ c K
    rw [←Real.rpow_mul_natCast hδ.le,Real.rpow_neg hδ.le]
    have H:δ^(2*e*2)*δ^b=δ^(4*e+b):=by rw [←Real.rpow_add hδ];congr 1;ring
    field_simp [show δ^b≠0 from (Real.rpow_pos_of_pos hδ _).ne']
    rw [show e*4=4*e by ring,←H] <;> ring
  have hq:q=δ^(2*e*(n:ℝ)+4*e+b)/8:=by
    unfold q c
    rw [hθ,←Real.rpow_mul_natCast hδ.le]
    rw [show δ^(2*e*(n:ℝ))*(δ^(4*e+b)/2)/4=δ^(2*e*(n:ℝ))*δ^(4*e+b)/8 by ring,←Real.rpow_add hδ]
    congr 1
    ring
  have hK':K'=(2:ℝ)^26*δ^(-(40*e+10*b)):=by
    unfold K'
    rw [hθ,zpow_neg,zpow_ofNat]
    change 65536*((δ^(4*e+b)/2)^10)⁻¹=2^26*δ^(-(40*e+10*b))
    rw [div_pow,inv_div,←Real.rpow_mul_natCast hδ.le,Real.rpow_neg hδ.le]
    have heq:(4*e+b)*(10:ℝ)=40*e+10*b:=by ring
    norm_num only [Nat.cast_ofNat]
    rw [heq]
    ring
  have hFrac:δ^η ≤ τmin/2*q:=by
    rw [hq]
    unfold τmin
    rw [show δ^e/2*(δ^(2*e*(n:ℝ)+4*e+b)/8)=δ^e*δ^(2*e*(n:ℝ)+4*e+b)/16 by ring,←Real.rpow_add hδ]
    have hExp:e+(2*e*(n:ℝ)+4*e+b) ≤ η/2:=by nlinarith [hen,heb,hbη]
    have hSmall:δ^(η/2) ≤ 1/16:=(hJ0 j hj).2.2.2.le
    have H:δ^(η/2)*δ^(η/2) ≤ δ^(e+(2*e*(n:ℝ)+4*e+b))/16:=by
      calc
        _ ≤ (1/16:ℝ)*δ^(η/2):=mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hδ.le _)
        _ ≤ (1/16:ℝ)*δ^(e+(2*e*(n:ℝ)+4*e+b)):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hExp) (by norm_num)
        _=_:=by ring
    rwa [←Real.rpow_add hδ,show η/2+η/2=η by ring] at H
  have hGain:2*K'^4/τmin ≤ δ^(-η):=by
    rw [hK']
    unfold τmin
    have heq:2*((2:ℝ)^26*δ^(-(40*e+10*b)))^4/δ^e=(2:ℝ)^105*δ^(-(161*e+40*b)):=by
      rw [mul_pow,←Real.rpow_mul_natCast hδ.le,div_eq_mul_inv,←Real.rpow_neg hδ.le]
      have H:δ^(-(40*e+10*b)*4)*δ^(-e)=δ^(-(161*e+40*b)):=by rw [←Real.rpow_add hδ];congr 1;ring
      calc
        _=2^105*(δ^(-(40*e+10*b)*4)*δ^(-e)):=by ring
        _=_:=by rw [H]
    rw [heq]
    have hExp:161*e+40*b ≤ η/2:=by linarith
    have hSm:(2:ℝ)^105*δ^(η/2) ≤ 1:=(hJ0 j hj).2.2.1.le
    have H:(2:ℝ)^105 ≤ δ^(-(η/2)):=by rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)];exact hSm
    calc
      _ ≤ (2:ℝ)^105*δ^(-(η/2)):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (by positivity)
      _ ≤ δ^(-(η/2))*δ^(-(η/2)):=mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hδ.le _)
      _=_:=by rw [←Real.rpow_add hδ,show -(η/2)+ -(η/2)= -η by ring]
  refine ⟨A',hA',B',hB',?_,hPlus.trans (mul_le_mul_of_nonneg_right hGain (Nat.cast_nonneg _)),hMinus.trans (mul_le_mul_of_nonneg_right hGain (Nat.cast_nonneg _))⟩
  have hA0:0 ≤ τmin/2*(A.card:ℝ):=by positivity
  have hB0:0 ≤ q*(B.card:ℝ):=by unfold q θ;positivity
  calc
    _ ≤ (τmin/2*q)*(A.card:ℝ)*(B.card:ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFrac (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _=(τmin/2*(A.card:ℝ))*(q*(B.card:ℝ)):=by ring
    _ ≤ _:=mul_le_mul hAL hBL hB0 (Nat.cast_nonneg _)
end
end R339.CSWZ

end

/-! ## R339.CSWZCommonGridParams -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma half_integer_away (z:ℤ): (1:ℝ)/2 ≤ |(z:ℝ)-1/2|:=by
  by_cases h:z ≤ 0
  · rw [le_abs]
    right
    have H:(z:ℝ) ≤ 0:=by exact_mod_cast h
    linarith
  · rw [le_abs]
    left
    have H:(1:ℝ) ≤ z:=by exact_mod_cast (show 1 ≤ z by omega)
    linarith

/-- One common dyadic coarse mesh for every local covariance
configuration. Both coarse and fine boundaries avoid zero by
half a fine cell. The aligned common box contains the prescribed
mass window and is small enough on the scale of active variances. -/
theorem common_dyadic_gaussian_grid (T0 p:ℝ)(hT0:0 < T0)(hp:0 < p)(M:ℕ)(hM:0 < M):
    ∃u N:ℕ,∃a η:ℝ,0 < η∧ - (T0+4) ≤ a ∧ a ≤  -T0 ∧
      T0 < a+N*dyScale u ∧ a+N*dyScale u ≤ T0+4∧
      (T0+4)*dyScale u ≤ p∧
      (∀i:ℕ,η ≤ |a+i*dyScale u|)∧
      (∀i:ℕ,η ≤ |a+i*(dyScale u/M)|):=by
  have hGoal:0 < min 1 (p/(T0+4)):=lt_min zero_lt_one (by positivity)
  have hLim:Tendsto (fun u:ℕ=>dyScale u) atTop (𝓝 0):=by
    simpa [Real.rpow_one] using dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)
  obtain ⟨u,hU⟩:=eventually_atTop.mp (hLim.eventually (gt_mem_nhds hGoal))
  let h:=dyScale u
  have hh:0 < h:=dyScale_pos u
  have hSmall:h < min 1 (p/(T0+4)):=hU u le_rfl
  have hh1:h ≤ 1:=(hSmall.trans_le (min_le_left _ _)).le
  have hBudget:(T0+4)*h ≤ p:=by
    have H:h < p/(T0+4):=hSmall.trans_le (min_le_right _ _)
    have H':h*(T0+4) < p:=(lt_div_iff₀ (by positivity)).mp H
    linarith
  have hM':0 < (M:ℝ):=by exact_mod_cast hM
  let K:=⌈T0/h⌉₊+1
  let N:=2*K+2
  let a:=-(K:ℝ)*h-h/(2*M)
  let η:=h/(2*M)
  have hη:0 < η:=by unfold η;positivity
  have hKLo:T0+h ≤ (K:ℝ)*h:=by
    have H:T0/h ≤ (⌈T0/h⌉₊:ℝ):=Nat.le_ceil _
    unfold K
    push_cast
    linarith [(div_le_iff₀ hh).mp H]
  have hKHi:(K:ℝ)*h ≤ T0+2*h:=by
    have H:(⌈T0/h⌉₊:ℝ) < T0/h+1:=Nat.ceil_lt_add_one (by positivity)
    unfold K
    push_cast
    have H':(⌈T0/h⌉₊:ℝ)-1 < T0/h:=by linarith
    linarith [(lt_div_iff₀ hh).mp H']
  have hηh:η ≤ h/2:=by
    unfold η
    apply div_le_div_of_nonneg_left hh.le (by norm_num) ?_
    have H:1 ≤ (M:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hM
    linarith
  have ha1: - (T0+4) ≤ a:=by unfold a;change -(T0+4) ≤ -(K:ℝ)*h-η;linarith
  have ha2:a ≤  -T0:=by unfold a;change -(K:ℝ)*h-η ≤  -T0;linarith
  have haN:a+(N:ℝ)*h=(K:ℝ)*h+2*h-η:=by unfold a N η;push_cast;ring
  have hb1:T0 < a+(N:ℝ)*h:=by rw [haN];linarith
  have hb2:a+(N:ℝ)*h ≤ T0+4:=by rw [haN];linarith
  have hFine:∀i:ℕ,η ≤ |a+(i:ℝ)*(h/M)|:=by
    intro i
    let z:ℤ:=(i:ℤ)-(K:ℤ)*(M:ℤ)
    have he:a+(i:ℝ)*(h/M)=(h/M)*((z:ℝ)-1/2):=by unfold a z;push_cast;field_simp;ring
    rw [he,abs_mul,abs_of_nonneg (by positivity:h/M≥0)]
    have H:=mul_le_mul_of_nonneg_left (half_integer_away z) (show 0 ≤ h/M by positivity)
    exact (by unfold η;ring : η=h/M*(1/2)).le.trans H
  have hCoarse:∀i:ℕ,η ≤ |a+(i:ℝ)*h|:=by
    intro i
    have he:(i:ℝ)*h=((i*M:ℕ):ℝ)*(h/M):=by push_cast;field_simp <;> ring
    rw [he]
    exact hFine (i*M)
  exact ⟨u,N,a,η,hη,ha1,ha2,hb1,hb2,hBudget,hCoarse,hFine⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZLocalEntropyGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma active_indices_card {d r:ℕ}(hr:r≤d):
    (Finset.univ.filter (fun i:Fin d=>i.val<r)).card=r:=by
  let e:Fin r↪Fin d:=⟨Fin.castLE hr,Fin.castLE_injective hr⟩
  have he:Finset.univ.filter (fun i:Fin d=>i.val<r)=(Finset.univ:Finset (Fin r)).map e:=by
    ext i
    constructor
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,rfl⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- Uniform actual local entropy increment for independent
centered finite summands. The same dyadic coarse scale works
for every covariance configuration obeying a common variance
upper bound and the first r eigenvalues bounded below. Rotated,
translated, and arbitrarily shifted native grid labels are allowed.
This is the quantitative rank-only saturation needed by the
Shmerkin small-sumset inverse argument. -/
theorem array_local_rank_entropy_gain {d:ℕ}(hd:Module.finrank ℝ E=d)(M:ℕ)(hM:0<M)(hLog:1≤Real.log M)
    (V p:ℝ)(hV:0≤V)(hp:0<p):
    ∃u:ℕ,∃ρ:ℝ,0<ρ∧∀l:List (FiniteArrayItem I E),
      (l.map fun A=>A.radius^2).sum≤V→(l.map fun A=>A.radius^3).sum≤ρ→
      ∀r:ℕ,r≤d→(∀i:Fin d,i.val<r→p≤covEigen hd l i)→
      ∀(b:OrthonormalBasis (Fin d) ℝ E)(a a':Fin d→ℝ),
      (r:ℝ)*(Real.log M-1)-2-2*Real.log ((2*d+3)^d:ℕ)≤
        orthGridEntropy (arrayFinite l) b a' (dyScale u/M)-orthGridEntropy (arrayFinite l) b a (dyScale u):=by
  let W:ℝ:=(d:ℝ)*Real.log M+1
  have hW:0<W:=by unfold W;have H:=mul_nonneg (Nat.cast_nonneg d) (show 0≤Real.log M by linarith);linarith
  let T0:ℝ:=1+(d:ℝ)*V*W
  have hT0:0<T0:=by unfold T0;positivity
  have hT1:1≤T0:=by
    unfold T0
    have H:0≤(d:ℝ)*V*W:=by positivity
    linarith
  have hTail:(d:ℝ)*V/T0^2≤1/W:=by
    have H:(d:ℝ)*V*W≤T0^2:=by
      calc
        _≤T0:=by unfold T0;linarith
        _≤_:=by have H':1*T0≤T0*T0:=mul_le_mul_of_nonneg_right hT1 hT0.le;simpa [pow_two] using H'
    apply (div_le_div_iff₀ (by positivity) hW).mpr
    simpa using H
  obtain ⟨u,N,a0,η,hη,ha1,ha2,hb1,hb2,hBudget,hCA,hFA⟩:=common_dyadic_gaussian_grid T0 p hT0 hp M hM
  let h:=dyScale u
  have hh:0<h:=dyScale_pos _
  obtain ⟨ρc,hρc,Hc⟩:=array_grid_entropy_close (I:=I) hd a0 h η hh hη N (fun i _=>hCA i) (show 0<(1/2:ℝ) by norm_num)
  obtain ⟨ρf,hρf,Hf⟩:=array_grid_entropy_close (I:=I) hd a0 (h/M) η (by positivity) hη (N*M) (fun i _=>hFA i) (show 0<(1/2:ℝ) by norm_num)
  refine ⟨u,min ρc ρf,lt_min hρc hρf,?_⟩
  intro l hL2 hL3 r hr hRank b a a'
  let b0:=covBasis hd l
  let v:=covEigen hd l
  let P:=arrayFinite l
  let A:=Finset.univ.filter (fun i:Fin d=>i.val<r)
  have hA:A.card=r:=active_indices_card hr
  have hv:∀i,0≤v i:=covEigen_nonneg hd l
  have hV':∀i,v i≤V:=fun i=>(covEigen_radius_bound hd l i).trans hL2
  have hGauss:arrayGaussian l=gaussianProduct b0 v:=(arrayGaussian_spectral hd l).trans (gaussianFinite_product b0 v hv)
  have hm:=gaussian_gridBox_mass_lower b0 v hv V T0 a0 h hT0 N ha2 hb1 hV'
  have hg:=gaussianGrid_entropy_gain b0 v hv a0 hh (show 0≤T0+4 by positivity) N M hM hLog ha1 hb2 A hp hBudget
    (fun i hi=>hRank i (Finset.mem_filter.mp hi).2)
  let t:ℝ:=(r:ℝ)*(Real.log M-1)
  have ht:0≤t:=mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hLog)
  have htW:t≤W:=by
    have H:(r:ℝ)≤d:=by exact_mod_cast hr
    have H':(r:ℝ)*Real.log M≤(d:ℝ)*Real.log M:=mul_le_mul_of_nonneg_right H (by linarith)
    unfold t W
    nlinarith [show 0≤(r:ℝ) by positivity]
  have hLoss:t-1≤t*(gaussianProduct b0 v).real (rectGridBox b0 a0 h N):=by
    have H:t*((d:ℝ)*V/T0^2)≤1:=by
      calc
        _≤t*(1/W):=mul_le_mul_of_nonneg_left hTail ht
        _≤W*(1/W):=mul_le_mul_of_nonneg_right htW (by positivity)
        _=_:=by field_simp
    have H':t*(1-(d:ℝ)*V/T0^2)≤t*(gaussianProduct b0 v).real (rectGridBox b0 a0 h N):=mul_le_mul_of_nonneg_left hm ht
    nlinarith
  rw [hA] at hg
  have hGain:t-1≤cellEntropy (arrayGaussian l) (rectGridPartition b0 a0 (h:=h/M) (by positivity) (N*M))-
      cellEntropy (arrayGaussian l) (rectGridPartition b0 a0 hh N):=by
    rw [hGauss]
    exact hLoss.trans hg
  have hc:=Hc l (hL3.trans (min_le_left _ _))
  have hf:=Hf l (hL3.trans (min_le_right _ _))
  rw [abs_lt] at hc hf
  have hActual:t-2≤cellEntropy P.law (rectGridPartition b0 a0 (h:=h/M) (by positivity) (N*M))-
      cellEntropy P.law (rectGridPartition b0 a0 hh N):=by
    rw [show P.law=arrayLaw l from arrayFinite_law l]
    exact le_of_lt (by linarith [hc.2,hf.1,hGain])
  have hFull:=hActual.trans (orthGrid_trunc_increment P b0 a0 hh N M hM)
  have hNativeFine:=orthGrid_entropy_oneway P b b0 a' (fun _=>a0) (h:=h/M) (by positivity)
  have hNativeCoarse:=orthGrid_entropy_oneway P b0 b (fun _=>a0) a hh
  change t-2-2*Real.log ((2*d+3)^d:ℕ)≤orthGridEntropy P b a' (h/M)-orthGridEntropy P b a h
  linarith

end
end R339.CSWZ

end

/-! ## R339.CSWZConditionalConcavity -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

lemma pushWeight_mixture {I J K:Type*}(S:Finset I)(T:Finset J)(w:J→I→ℝ)(p:J→ℝ)(f:I→K)(z:K):
    pushWeight S (fun x=>∑j∈T,p j*w j x) f z=∑j∈T,p j*pushWeight S (w j) f z:=by
  unfold pushWeight
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

lemma weighted_fiber_entropy_concave {I J K:Type*}(S:Finset I)(T:Finset J)(w:J→I→ℝ)(p:J→ℝ)(f:I→K)
    (hp:∀j∈T,0 ≤ p j)(hw:∀j∈T,∀i∈S,0 ≤ w j i)(z:K):
    (∑j∈T,p j*pushWeight S (w j) f z*
      shannon (S.filter fun i=>f i=z) (fun i=>w j i/pushWeight S (w j) f z)) ≤ 
      pushWeight S (fun i=>∑j∈T,p j*w j i) f z*
      shannon (S.filter fun i=>f i=z) (fun i=>(∑j∈T,p j*w j i)/pushWeight S (fun i=>∑j∈T,p j*w j i) f z):=by
  let F:=S.filter (fun i=>f i=z)
  let q:=fun j=>pushWeight S (w j) f z
  let C:=∑j∈T,p j*q j
  have hq:∀j∈T,0 ≤ q j:=fun j hj=>pushWeight_nonneg S (w j) f (hw j hj) z
  have hC:0 ≤ C:=Finset.sum_nonneg fun j hj=>mul_nonneg (hp j hj) (hq j hj)
  rw [pushWeight_mixture]
  change _ ≤ C*shannon F (fun i=>(∑j∈T,p j*w j i)/C)
  by_cases h0:C=0
  · have hZero:∀j∈T,p j*q j=0:=by
      intro j hj
      exact le_antisymm ((Finset.single_le_sum (fun j hj=>mul_nonneg (hp j hj) (hq j hj)) hj).trans_eq h0) (mul_nonneg (hp j hj) (hq j hj))
    rw [h0,zero_mul]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j hj
    change p j*q j*_=0
    rw [hZero j hj,zero_mul]
  have hC':0<C:=lt_of_le_of_ne hC (Ne.symm h0)
  let mixFrac:=fun j=>p j*q j/C
  have hmixFrac:∀j∈T,0 ≤ mixFrac j:=fun j hj=>div_nonneg (mul_nonneg (hp j hj) (hq j hj)) hC
  have hmixFracsum:∑j∈T,mixFrac j=1:=by unfold mixFrac;rw [←Finset.sum_div];change C/C=1;exact div_self h0
  have hIdentity:∀i∈F,(∑j∈T,mixFrac j*(w j i/q j))=(∑j∈T,p j*w j i)/C:=by
    intro i hi
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hq0:q j=0
    · have hwi:w j i=0:=pushWeight_eq_zero_fiber S (w j) f (hw j hj) hq0 i hi
      simp [mixFrac,hq0,hwi]
    · unfold mixFrac
      field_simp <;> ring
  have H:=shannon_mixture_concave T F (fun j i=>w j i/q j) mixFrac hmixFrac hmixFracsum
    (fun j hj i hi=>div_nonneg (hw j hj i (Finset.mem_filter.mp hi).1) (hq j hj))
  have hH:shannon F (fun i=>∑j∈T,mixFrac j*(w j i/q j))=shannon F (fun i=>(∑j∈T,p j*w j i)/C):=by
    unfold shannon
    exact Finset.sum_congr rfl fun i hi=>congrArg Real.negMulLog (hIdentity i hi)
  rw [hH] at H
  have H':C*(∑j∈T,mixFrac j*shannon F (fun i=>w j i/q j)) ≤ C*shannon F (fun i=>(∑j∈T,p j*w j i)/C):=mul_le_mul_of_nonneg_left H hC
  rw [Finset.mul_sum] at H'
  convert H' using 1
  apply Finset.sum_congr rfl
  intro j hj
  change p j*q j*shannon F (fun i=>w j i/q j)=C*(mixFrac j*shannon F (fun i=>w j i/q j))
  unfold mixFrac
  field_simp

/-- Genuine concavity of conditional Shannon entropy under finite
mixtures, proved at each actual coarse fiber. Zero-mass fibers
are handled explicitly. -/
theorem conditional_entropy_mixture {I J K:Type*}(S:Finset I)(T:Finset J)(w:J→I→ℝ)(p:J→ℝ)(f:I→K)
    (hp:∀j∈T,0 ≤ p j)(hw:∀j∈T,∀i∈S,0 ≤ w j i):
    (∑j∈T,p j*(shannon S (w j)-shannon (S.image f) (pushWeight S (w j) f))) ≤ 
      shannon S (fun i=>∑j∈T,p j*w j i)-
        shannon (S.image f) (pushWeight S (fun i=>∑j∈T,p j*w j i) f):=by
  have hMix:∀i∈S,0 ≤ ∑j∈T,p j*w j i:=fun i hi=>Finset.sum_nonneg fun j hj=>mul_nonneg (hp j hj) (hw j hj i hi)
  have he:∀j∈T,shannon S (w j)-shannon (S.image f) (pushWeight S (w j) f)=
      ∑z∈S.image f,pushWeight S (w j) f z*shannon (S.filter fun i=>f i=z) (fun i=>w j i/pushWeight S (w j) f z):=by
    intro j hj
    rw [shannon_chain S (w j) f (hw j hj),add_sub_cancel_left]
  rw [shannon_chain S _ f hMix,add_sub_cancel_left]
  rw [Finset.sum_congr rfl (fun j hj=>by rw [he j hj])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z hz
  simp_rw [←mul_assoc]
  exact weighted_fiber_entropy_concave S T w p f hp hw z

end
end R339.CSWZ

end

/-! ## R339.CSWZFiniteMixture -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000

variable {I J K E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def FinProbability.padded (P:FinProbability E)(x:E):ℝ:=if x∈P.points then P.weights x else 0
lemma FinProbability.padded_nonneg (P:FinProbability E)(x:E):0≤P.padded x:=by
  unfold FinProbability.padded
  by_cases h:x∈P.points
  · rw [if_pos h];exact P.nonneg x h
  · simp [h]

lemma FinProbability.padded_sum (P:FinProbability E)(S:Finset E)(hP:P.points⊆S):
    ∑x∈S,P.padded x=1:=by
  unfold FinProbability.padded
  rw [←Finset.sum_filter,show S.filter (fun x=>x∈P.points)=P.points from by ext x;simp only [Finset.mem_filter];exact ⟨fun H=>H.2,fun H=>⟨hP H,H⟩⟩,P.mass]

lemma FinProbability.law_singleton (P:FinProbability E)(x:E):P.law.real {x}=P.padded x:=by
  unfold FinProbability.law FinProbability.padded
  rw [finiteLaw_apply_real _ _ _ P.nonneg _ (measurableSet_singleton x)]
  by_cases hx:x∈P.points
  · rw [if_pos hx]
    have he:P.points.filter (fun i=>id i∈({x}:Set E))={x}:=by ext y;simp only [Finset.mem_filter,id_eq,Set.mem_singleton_iff,Finset.mem_singleton];exact ⟨fun H=>H.2,fun H=>⟨H.symm ▸ hx,H⟩⟩
    simp [Finset.sum_filter,hx]
  · rw [if_neg hx]
    have he:P.points.filter (fun i=>id i∈({x}:Set E))=∅:=by ext y;simp only [Finset.mem_filter,id_eq,Set.mem_singleton_iff,Finset.notMem_empty,iff_false];exact fun H=>hx (H.2 ▸ H.1)
    simp [Finset.sum_filter,hx]

lemma FinProbability.padded_push (P:FinProbability E)(S:Finset E)(hP:P.points⊆S)(f:E→J)(j:J):
    pushWeight S P.padded f j=pushWeight P.points P.weights f j:=by
  unfold pushWeight FinProbability.padded
  rw [←Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun H=>⟨H.2,H.1.2⟩,fun H=>⟨⟨hP H.1,H.2⟩,H.1⟩⟩

lemma FinProbability.entropy_padding (P:FinProbability E)(S:Finset E)(hP:P.points⊆S)(f:E→J):
    partitionEntropy S P.padded f=partitionEntropy P.points P.weights f:=by
  unfold partitionEntropy shannon
  simp_rw [P.padded_push S hP f]
  symm
  apply Finset.sum_subset (Finset.image_subset_image hP)
  intro j hj hn
  have he:P.points.filter (fun x=>f x=j)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hn (Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)
  simp [pushWeight,he]

lemma FinProbability.entropy_law_congr (P Q:FinProbability E)(h:P.law=Q.law)(f:E→J):
    partitionEntropy P.points P.weights f=partitionEntropy Q.points Q.weights f:=by
  let S:=P.points∪Q.points
  rw [←P.entropy_padding S Finset.subset_union_left f,←Q.entropy_padding S Finset.subset_union_right f]
  congr 1
  funext x
  rw [←P.law_singleton x,←Q.law_singleton x,h]

def FinProbability.mixture (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)
    (hp:∀i∈T,0≤p i)(hMass:∑i∈T,p i=1):FinProbability E where
  points:=T.biUnion (fun i=>(P i).points)
  weights:=fun x=>∑i∈T,p i*(P i).padded x
  nonneg:=fun x hx=>Finset.sum_nonneg fun i hi=>mul_nonneg (hp i hi) ((P i).padded_nonneg x)
  mass:=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    have H:∀i∈T,∑x∈T.biUnion (fun j=>(P j).points),(P i).padded x=1:=fun i hi=>(P i).padded_sum _ (fun x hx=>Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)
    rw [Finset.sum_congr rfl (fun i hi=>by rw [H i hi,mul_one]),hMass]

lemma FinProbability.mixture_law (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)(hp:∀i∈T,0≤p i)(hMass:∑i∈T,p i=1):
    (FinProbability.mixture T p P hp hMass).law=∑i∈T,ENNReal.ofReal (p i) • (P i).law:=by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_finsetSum_measure]
  unfold FinProbability.mixture FinProbability.law
  rw [lintegral_finiteLaw]
  simp_rw [lintegral_smul_measure,lintegral_finiteLaw,smul_eq_mul]
  have he:∀x:E,ENNReal.ofReal (∑i∈T,p i*(P i).padded x)=∑i∈T,ENNReal.ofReal (p i)*ENNReal.ofReal ((P i).padded x):=by
    intro x
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>mul_nonneg (hp i hi) ((P i).padded_nonneg x))]
    exact Finset.sum_congr rfl fun i hi=>ENNReal.ofReal_mul (hp i hi)
  simp_rw [he,Finset.sum_mul,id_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hInner:(∑x∈T.biUnion (fun i=>(P i).points),ENNReal.ofReal ((P i).padded x)*f x)=
      ∑x∈(P i).points,ENNReal.ofReal ((P i).weights x)*f x:=by
    calc
      _=∑x∈(P i).points,ENNReal.ofReal ((P i).padded x)*f x:=(Finset.sum_subset (fun x hx=>Finset.mem_biUnion.mpr ⟨i,hi,hx⟩) (fun x hx hn=>by simp [FinProbability.padded,hn])).symm
      _=_:=Finset.sum_congr rfl fun x hx=>by simp [FinProbability.padded,hx]
  simp_rw [mul_assoc,←Finset.mul_sum,hInner]

/-- Conditional entropy concavity for mixtures of genuine
finite probability distributions with varying supports. -/
theorem FinProbability.mixture_entropy_increment (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)
    (hp:∀i∈T,0≤p i)(hMass:∑i∈T,p i=1)(f:E→J)(g:J→K):
    ∑i∈T,p i*(partitionEntropy (P i).points (P i).weights f-partitionEntropy (P i).points (P i).weights (g∘f))≤
      partitionEntropy (FinProbability.mixture T p P hp hMass).points (FinProbability.mixture T p P hp hMass).weights f-
      partitionEntropy (FinProbability.mixture T p P hp hMass).points (FinProbability.mixture T p P hp hMass).weights (g∘f):=by
  let S:=T.biUnion (fun i=>(P i).points)
  let w:=fun i=>pushWeight S (P i).padded f
  let F:=S.image f
  have hw:∀i∈T,∀j∈F,0≤w i j:=fun i hi j hj=>pushWeight_nonneg S (P i).padded f (fun x hx=>(P i).padded_nonneg x) j
  have H:=conditional_entropy_mixture F T w p g hp hw
  have hs:∀i∈T,(P i).points⊆S:=fun i hi x hx=>Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
  have hF:∀i∈T,shannon F (w i)=partitionEntropy (P i).points (P i).weights f:=
    fun i hi=>(P i).entropy_padding S (hs i hi) f
  have hG:∀i∈T,shannon (F.image g) (pushWeight F (w i) g)=partitionEntropy (P i).points (P i).weights (g∘f):=by
    intro i hi
    unfold F w
    rw [show pushWeight (S.image f) (pushWeight S (P i).padded f) g=pushWeight S (P i).padded (g∘f) from funext (pushWeight_comp S (P i).padded f g),Finset.image_image]
    exact (P i).entropy_padding S (hs i hi) (g∘f)
  have hMix:pushWeight S (fun x=>∑i∈T,p i*(P i).padded x) f=(fun j=>∑i∈T,p i*w i j):=
    funext (pushWeight_mixture S T (fun i=>(P i).padded) p f)
  have hMixG:pushWeight F (fun j=>∑i∈T,p i*w i j) g=pushWeight S (fun x=>∑i∈T,p i*(P i).padded x) (g∘f):=by
    rw [←hMix]
    exact funext (pushWeight_comp S (fun x=>∑i∈T,p i*(P i).padded x) f g)
  have hEq:(∑i∈T,p i*(partitionEntropy (P i).points (P i).weights f-partitionEntropy (P i).points (P i).weights (g∘f)))=
      ∑i∈T,p i*(shannon F (w i)-shannon (F.image g) (pushWeight F (w i) g)):=Finset.sum_congr rfl fun i hi=>by rw [hF i hi,hG i hi]
  rw [hEq]
  unfold FinProbability.mixture partitionEntropy
  change _≤ shannon F (pushWeight S (fun x=>∑i∈T,p i*(P i).padded x) f)-
    shannon (S.image (g∘f)) (pushWeight S (fun x=>∑i∈T,p i*(P i).padded x) (g∘f))
  rw [hMix,←hMixG,←Finset.image_image]
  exact H
end
end R339.CSWZ

end

/-! ## R339.CSWZFiniteAffineLaw -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E I J:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma finiteLaw_map (S:Finset I)(w:I→ℝ)(X:I→E)(f:E→E)(hf:Measurable f):
    (finiteLaw S w X).map f=finiteLaw S w (f∘X):=by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf,lintegral_finiteLaw,lintegral_finiteLaw]
  rfl

def FinProbability.map (P:FinProbability E)(f:E→E):FinProbability E:=
  FinProbability.ofAtoms P.points P.weights f P.nonneg P.mass

lemma FinProbability.map_law (P:FinProbability E)(f:E→E)(hf:Measurable f):
    (P.map f).law=P.law.map f:=by
  unfold FinProbability.map
  rw [FinProbability.ofAtoms_law]
  unfold FinProbability.law
  rw [finiteLaw_map _ _ _ _ hf]
  rfl

lemma FinProbability.map_entropy (P:FinProbability E)(f:E→E)(g:E→J):
    partitionEntropy (P.map f).points (P.map f).weights g=partitionEntropy P.points P.weights (g∘f):=by
  exact partitionEntropy_compose P.points P.weights f g

def FinProbability.convolveList : List (FinProbability E)→FinProbability E
  | []=>FinProbability.zero
  | P::L=>P.conv (FinProbability.convolveList L)
lemma FinProbability.convolveList_law (l:List (FinProbability E)):
    (FinProbability.convolveList l).law=sumLaw (l.map FinProbability.law):=by
  induction l with
  |nil=>exact FinProbability.zero_law
  |cons P L ih=>
    change (P.conv (FinProbability.convolveList L)).law=P.law∗sumLaw (L.map FinProbability.law)
    rw [FinProbability.conv_law,ih]

lemma measure_conv_affine (μ ν:Measure E)[IsProbabilityMeasure μ][IsProbabilityMeasure ν](t:ℝ)(c e:E):
    (μ.map (fun x=>t•x-c))∗(ν.map (fun y=>t•y-e))=(μ∗ν).map (fun z=>t•z-(c+e)):=by
  unfold Measure.conv
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [Function.comp_def,smul_add]
  abel

/-- Local probability laws with a genuine pairwise support
diameter bound (not an assumption about the mean). -/
structure LocalProbability (E:Type*) [NormedAddCommGroup E] where
  prob:FinProbability E
  diam:ℝ
  diam_nonneg:0≤diam
  bound:∀x∈prob.points,∀y∈prob.points,‖x-y‖≤diam

def LocalProbability.mean (P:LocalProbability E):E:=finiteMean P.prob.points P.prob.weights id
lemma LocalProbability.centered_bound (P:LocalProbability E)(x:E)(hx:x∈P.prob.points):
    ‖x-P.mean‖≤P.diam:=by
  have he:x-P.mean=∑y∈P.prob.points,P.prob.weights y • (x-y):=by
    unfold LocalProbability.mean finiteMean
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_smul,P.prob.mass,one_smul]
    rfl
  rw [he]
  calc
    _≤∑y∈P.prob.points,‖P.prob.weights y • (x-y)‖:=norm_sum_le _ _
    _≤∑y∈P.prob.points,P.prob.weights y*P.diam:=by
      apply Finset.sum_le_sum
      intro y hy
      rw [norm_smul,Real.norm_of_nonneg (P.prob.nonneg y hy)]
      exact mul_le_mul_of_nonneg_left (P.bound x hx y hy) (P.prob.nonneg y hy)
    _=_:=by rw [←Finset.sum_mul,P.prob.mass,one_mul]

lemma LocalProbability.scaled_mean (P:LocalProbability E)(t:ℝ):
    finiteMean P.prob.points P.prob.weights (fun x=>t•x)=t•P.mean:=by
  unfold LocalProbability.mean finiteMean
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact smul_comm _ _ _

def localScaledItem (P:LocalProbability E)(t:ℝ)(ht:0≤t):FiniteArrayItem E E where
  support:=P.prob.points
  weights:=P.prob.weights
  values:=fun x=>t•x
  radius:=t*P.diam
  radius_nonneg:=mul_nonneg ht P.diam_nonneg
  weights_nonneg:=P.prob.nonneg
  mass_one:=P.prob.mass
  centered_bound:=by
    intro x hx
    rw [P.scaled_mean,←smul_sub,norm_smul,Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (P.centered_bound x hx) ht

lemma localScaledItem_law (P:LocalProbability E)(t:ℝ)(ht:0≤t):
    (localScaledItem P t ht).law=P.prob.law.map (fun x=>t•x-t•P.mean):=by
  unfold FiniteArrayItem.law FinProbability.law
  rw [finiteLaw_map _ _ _ _ (by fun_prop)]
  congr 1
  funext x
  unfold FiniteArrayItem.centered
  change t•x-finiteMean P.prob.points P.prob.weights (fun y=>t•y)=t•x-t•P.mean
  rw [P.scaled_mean]

def localArrayShift (l:List (LocalProbability E))(t:ℝ):E:= (l.map fun P=>t•P.mean).sum

lemma localScaledArray_law (l:List (LocalProbability E))(t:ℝ)(ht:0≤t):
    arrayLaw (l.map fun P=>localScaledItem P t ht)=
    (FinProbability.convolveList (l.map LocalProbability.prob)).law.map (fun x=>t•x-localArrayShift l t):=by
  induction l with
  |nil=>
    simp [arrayLaw,sumLaw,FinProbability.convolveList,FinProbability.zero_law,localArrayShift,Measure.map_dirac' (by fun_prop : Measurable (fun x:E=>t•x))]
  |cons P L ih=>
    change (localScaledItem P t ht).law∗arrayLaw (L.map fun P=>localScaledItem P t ht)=
      (P.prob.conv (FinProbability.convolveList (L.map LocalProbability.prob))).law.map (fun x=>t•x-(t•P.mean+localArrayShift L t))
    rw [FinProbability.conv_law,localScaledItem_law,ih]
    exact measure_conv_affine _ _ t _ _

lemma affine_gridCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(t:ℝ)(ht:0<t)(c:E){h:ℝ}(hh:0<h)(x:E):
    orthGridCode b (fun i=>t*a i-basisCoord b i c) h (t•x-c)=orthGridCode b a (h/t) x:=by
  funext i
  unfold orthGridCode
  simp only [map_sub,map_smul,smul_eq_mul]
  congr 1
  field_simp
  ring

/-- Exact scaling and translation transfer for the actual
finite-array entropy, including its nonzero mean shift. -/
theorem localScaledArray_entropy {d:ℕ}(l:List (LocalProbability E))(t:ℝ)(ht:0<t)
    (b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h):
    orthGridEntropy (arrayFinite (l.map fun P=>localScaledItem P t ht.le)) b
      (fun i=>t*a i-basisCoord b i (localArrayShift l t)) h=
    orthGridEntropy (FinProbability.convolveList (l.map LocalProbability.prob)) b a (h/t):=by
  let P:=FinProbability.convolveList (l.map LocalProbability.prob)
  let F:=fun x:E=>t•x-localArrayShift l t
  let g:=orthGridCode b (fun i=>t*a i-basisCoord b i (localArrayShift l t)) h
  have hLaw:(arrayFinite (l.map fun Q=>localScaledItem Q t ht.le)).law=(P.map F).law:=by
    rw [arrayFinite_law,FinProbability.map_law P F (by fun_prop)]
    exact localScaledArray_law l t ht.le
  unfold orthGridEntropy
  rw [FinProbability.entropy_law_congr _ _ hLaw g,FinProbability.map_entropy P F g]
  have he:g∘F=orthGridCode b a (h/t):=funext (affine_gridCode b a t ht (localArrayShift l t) hh)
  rw [he]

end
end R339.CSWZ

end

/-! ## R339.CSWZRepeatedMixture -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000
variable {I J E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma FinProbability.mixture_lintegral (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)
    (hp:∀i∈T,0≤p i)(hm:∑i∈T,p i=1)(f:E→ℝ≥0∞):
    (∫⁻ x,f x ∂(FinProbability.mixture T p P hp hm).law)=
      ∑i∈T,ENNReal.ofReal (p i)*(∫⁻x,f x ∂(P i).law):=by
  rw [FinProbability.mixture_law,lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul]

lemma productWeight_nonneg (T:Finset I)(S:Finset J)(p:I→ℝ)(q:J→ℝ)
    (hp:∀i∈T,0≤p i)(hq:∀j∈S,0≤q j):
    ∀z∈T×ˢS,0≤p z.1*q z.2:=fun z hz=>mul_nonneg (hp _ (Finset.mem_product.mp hz).1) (hq _ (Finset.mem_product.mp hz).2)

lemma productWeight_mass (T:Finset I)(S:Finset J)(p:I→ℝ)(q:J→ℝ)
    (hp:∑i∈T,p i=1)(hq:∑j∈S,q j=1):
    ∑z∈T×ˢS,p z.1*q z.2=1:=by
  rw [Finset.sum_product]
  simp_rw [←Finset.mul_sum,hq,mul_one]
  exact hp

theorem FinProbability.mixture_conv (T:Finset I)(S:Finset J)(p:I→ℝ)(q:J→ℝ)
    (P:I→FinProbability E)(Q:J→FinProbability E)
    (hp:∀i∈T,0≤p i)(hq:∀j∈S,0≤q j)(hm:∑i∈T,p i=1)(hn:∑j∈S,q j=1):
    (FinProbability.mixture T p P hp hm).law∗(FinProbability.mixture S q Q hq hn).law=
      (FinProbability.mixture (T×ˢS) (fun z=>p z.1*q z.2) (fun z=>(P z.1).conv (Q z.2))
        (productWeight_nonneg T S p q hp hq) (productWeight_mass T S p q hm hn)).law:=by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_conv hf,FinProbability.mixture_lintegral,FinProbability.mixture_lintegral,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [FinProbability.mixture_lintegral,FinProbability.conv_law,Measure.lintegral_conv hf]
  unfold FinProbability.law
  simp_rw [lintegral_finiteLaw,id_eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_mul (hp i hi)]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ac_rfl

def choices (T:Finset I):ℕ→Finset (List I)
  | 0 =>{[]}
  | k+1 =>(T×ˢchoices T k).image (fun z=>z.1::z.2)

lemma choices_cons_injective:Function.Injective (fun z:I×List I=>z.1::z.2):=by
  intro x y h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

lemma mem_choices {T:Finset I}{k:ℕ}{l:List I}:l∈choices T k↔l.length=k ∧ ∀i∈l,i∈T:=by
  induction k generalizing l with
  |zero=>cases l <;> simp [choices]
  |succ k ih=>
    cases l with
    |nil=>simp [choices]
    |cons i l=>
      simp only [choices,Finset.mem_image,Finset.mem_product,List.length_cons,Nat.add_right_cancel_iff,List.mem_cons]
      constructor
      · rintro ⟨⟨a,L⟩,⟨ha,hL⟩,h⟩
        obtain ⟨rfl,rfl⟩:=List.cons.inj h
        exact ⟨(ih.mp hL).1,fun j hj=>hj.elim (fun h=>h.symm ▸ ha) ((ih.mp hL).2 j)⟩
      · rintro ⟨hk,hl⟩
        exact ⟨(i,l),⟨hl i (Or.inl rfl),ih.mpr ⟨hk,fun j hj=>hl j (Or.inr hj)⟩⟩,rfl⟩

def choiceWeight (p:I→ℝ)(l:List I):ℝ:=(l.map p).prod
lemma choiceWeight_nonneg {T:Finset I}(p:I→ℝ)(hp:∀i∈T,0≤p i){k:ℕ}:
    ∀l∈choices T k,0≤choiceWeight p l:=by
  intro l hl
  unfold choiceWeight
  apply List.prod_nonneg
  intro x hx
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
  exact hp i ((mem_choices.mp hl).2 i hi)

lemma choiceWeight_mass (T:Finset I)(p:I→ℝ)(hm:∑i∈T,p i=1)(k:ℕ):
    ∑l∈choices T k,choiceWeight p l=1:=by
  induction k with
  |zero=>simp [choices,choiceWeight]
  |succ k ih=>
    rw [choices,Finset.sum_image (fun _ _ _ _ h=>choices_cons_injective h),Finset.sum_product]
    change (∑i∈T,∑l∈choices T k,p i*choiceWeight p l)=1
    simp_rw [←Finset.mul_sum,ih,mul_one]
    exact hm

def choiceConv (P:I→FinProbability E)(l:List I):FinProbability E:=
  FinProbability.convolveList (l.map P)

theorem FinProbability.repeated_mixture_law (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)
    (hp:∀i∈T,0≤p i)(hm:∑i∈T,p i=1)(k:ℕ):
    (FinProbability.convolveList (List.replicate k (FinProbability.mixture T p P hp hm))).law=
    (FinProbability.mixture (choices T k) (choiceWeight p) (choiceConv P)
      (choiceWeight_nonneg p hp) (choiceWeight_mass T p hm k)).law:=by
  induction k with
  |zero=>
    rw [FinProbability.mixture_law]
    simp [choices,choiceWeight,choiceConv,FinProbability.convolveList]
  |succ k ih=>
    rw [List.replicate_succ,FinProbability.convolveList,FinProbability.conv_law,ih,FinProbability.mixture_conv]
    rw [FinProbability.mixture_law,FinProbability.mixture_law,choices,
      Finset.sum_image (fun _ _ _ _ h=>choices_cons_injective h)]
    rfl

end
end R339.CSWZ

end

/-! ## R339.CSWZUniformConditioning -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000
variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def uniformProb (S:Finset E)(hS:S.Nonempty):FinProbability E where
  points:=S
  weights:=fun _=>(S.card:ℝ)⁻¹
  nonneg:=fun _ _=>by positivity
  mass:=by
    have h:(S.card:ℝ)≠0:=by exact_mod_cast hS.card_pos.ne'
    simp [h]

def uniformSlice (S:Finset E)(f:E→I)(i:I):FinProbability E:=
  if h:(S.filter (fun x=>f x=i)).Nonempty then uniformProb _ h else FinProbability.zero

def uniformSliceWeight (S:Finset E)(f:E→I)(i:I):ℝ:=
  ((S.filter (fun x=>f x=i)).card:ℝ)/S.card

lemma uniformSlice_nonempty {S:Finset E}{f:E→I}{i:I}(hi:i∈S.image f):
    (S.filter (fun x=>f x=i)).Nonempty:=by
  obtain ⟨x,hx,h⟩:=Finset.mem_image.mp hi
  exact ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩

lemma uniformSliceWeight_nonneg (S:Finset E)(f:E→I):∀i∈S.image f,0≤uniformSliceWeight S f i:=by
  intro i hi
  unfold uniformSliceWeight
  positivity

lemma uniformSliceWeight_mass (S:Finset E)(hS:S.Nonempty)(f:E→I):
    ∑i∈S.image f,uniformSliceWeight S f i=1:=by
  unfold uniformSliceWeight
  rw [←Finset.sum_div,←Nat.cast_sum,←Finset.card_eq_sum_card_fiberwise (s:=S) (t:=S.image f) (f:=f) (fun x hx=>Finset.mem_image_of_mem f hx)]
  exact div_self (by exact_mod_cast hS.card_pos.ne')

lemma uniformSlice_points {S:Finset E}{f:E→I}{i:I}(hi:i∈S.image f):
    (uniformSlice S f i).points=S.filter (fun x=>f x=i):=by
  unfold uniformSlice
  rw [dif_pos (uniformSlice_nonempty hi)]
  rfl

lemma uniformSlice_weights {S:Finset E}{f:E→I}{i:I}(hi:i∈S.image f)(x:E):
    (uniformSlice S f i).weights x=((S.filter (fun x=>f x=i)).card:ℝ)⁻¹:=by
  unfold uniformSlice
  rw [dif_pos (uniformSlice_nonempty hi)]
  rfl

/-- Actual disintegration of uniform counting law into all
nonempty conditional fibers of an arbitrary finite partition. -/
theorem uniformProb_mixture_law (S:Finset E)(hS:S.Nonempty)(f:E→I):
    (uniformProb S hS).law=
    (FinProbability.mixture (S.image f) (uniformSliceWeight S f) (uniformSlice S f)
      (uniformSliceWeight_nonneg S f) (uniformSliceWeight_mass S hS f)).law:=by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [FinProbability.mixture_lintegral]
  unfold FinProbability.law
  simp_rw [lintegral_finiteLaw,id_eq]
  change (∑x∈S,ENNReal.ofReal ((S.card:ℝ)⁻¹)*g x)=_
  calc
    _=∑i∈S.image f,∑x∈S.filter (fun y=>f y=i),ENNReal.ofReal ((S.card:ℝ)⁻¹)*g x:=
      (Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem f hx) _).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [uniformSlice_points hi]
      simp_rw [uniformSlice_weights hi,Finset.mul_sum,←mul_assoc]
      have hc:((S.filter (fun x=>f x=i)).card:ℝ)≠0:=by exact_mod_cast (uniformSlice_nonempty hi).card_pos.ne'
      have he:uniformSliceWeight S f i*((S.filter (fun x=>f x=i)).card:ℝ)⁻¹=(S.card:ℝ)⁻¹:=by
        unfold uniformSliceWeight
        field_simp <;> ring
      rw [←ENNReal.ofReal_mul (uniformSliceWeight_nonneg S f i hi),he]

def uniformLocalSlice (S:Finset E)(f:E→I)(i:I)(D:ℝ)(hD:0≤D)
    (hBound:∀x∈S,∀y∈S,f x=f y→‖x-y‖≤D):LocalProbability E where
  prob:=uniformSlice S f i
  diam:=D
  diam_nonneg:=hD
  bound:=by
    intro x hx y hy
    by_cases hi:i∈S.image f
    · rw [uniformSlice_points hi] at hx hy
      exact hBound x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · have H:¬(S.filter (fun x=>f x=i)).Nonempty:=by
        intro h
        obtain ⟨z,hz⟩:=h
        exact hi (Finset.mem_image.mpr ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩)
      simp [uniformSlice,H,FinProbability.zero] at hx hy
      simpa [hx,hy] using hD

lemma uniformSlice_child_mass {S:Finset E}{f:E→I}{i:I}(hi:i∈S.image f)
    {J:Type*}(g:E→J)(j:J):
    pushWeight (uniformSlice S f i).points (uniformSlice S f i).weights g j=
    (((S.filter (fun x=>f x=i)).filter (fun x=>g x=j)).card:ℝ)/(S.filter (fun x=>f x=i)).card:=by
  unfold pushWeight
  rw [uniformSlice_points hi]
  simp_rw [uniformSlice_weights hi]
  simp [div_eq_mul_inv]

end
end R339.CSWZ

end

/-! ## R339.CSWZUniformSumEntropy -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal RealInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 4000000
variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def repeatedProb (P:FinProbability E)(k:ℕ):FinProbability E:=
  FinProbability.convolveList (List.replicate k P)

lemma repeatedProb_law_congr (P Q:FinProbability E)(h:P.law=Q.law)(k:ℕ):
    (repeatedProb P k).law=(repeatedProb Q k).law:=by
  induction k with
  |zero=>rfl
  |succ k ih=>
    change (P.conv (repeatedProb P k)).law=(Q.conv (repeatedProb Q k)).law
    rw [FinProbability.conv_law,FinProbability.conv_law,h,ih]

lemma repeatedProb_points (P:FinProbability E)(k:ℕ):
    (repeatedProb P k).points=k • P.points:=by
  induction k with
  |zero=>rfl
  |succ k ih=>
    change (P.conv (repeatedProb P k)).points=_
    rw [show (P.conv (repeatedProb P k)).points=P.points+(repeatedProb P k).points from rfl,ih,succ_nsmul,add_comm]

theorem uniform_repeated_conditional_gain (S:Finset E)(hS:S.Nonempty)(f:E→I)(k:ℕ)
    {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)(M:ℕ)(hM:0<M)(c:ℝ)
    (hLocal:∀l∈choices (S.image f) k,
      c≤orthGridEntropy (choiceConv (uniformSlice S f) l) b a (h/M)-
        orthGridEntropy (choiceConv (uniformSlice S f) l) b a h):
    c≤orthGridEntropy (repeatedProb (uniformProb S hS) k) b a (h/M)-
      orthGridEntropy (repeatedProb (uniformProb S hS) k) b a h:=by
  let T:=S.image f
  let p:=uniformSliceWeight S f
  let P:=uniformSlice S f
  let Q:=FinProbability.mixture T p P (uniformSliceWeight_nonneg S f) (uniformSliceWeight_mass S hS f)
  let R:=FinProbability.mixture (choices T k) (choiceWeight p) (choiceConv P)
    (choiceWeight_nonneg p (uniformSliceWeight_nonneg S f)) (choiceWeight_mass T p (uniformSliceWeight_mass S hS f) k)
  have hLaw:(repeatedProb (uniformProb S hS) k).law=R.law:=by
    calc
      _=(repeatedProb Q k).law:=repeatedProb_law_congr _ _ (uniformProb_mixture_law S hS f) k
      _=R.law:=FinProbability.repeated_mixture_law T p P _ _ k
  have hComp:codeGridParent M∘orthGridCode b a (h/M)=orthGridCode b a h:=funext fun x=>(orthGrid_parent_code b a hh M hM x).symm
  have H:=FinProbability.mixture_entropy_increment (choices T k) (choiceWeight p) (choiceConv P)
    (choiceWeight_nonneg p (uniformSliceWeight_nonneg S f)) (choiceWeight_mass T p (uniformSliceWeight_mass S hS f) k)
    (orthGridCode b a (h/M)) (codeGridParent M)
  rw [hComp] at H
  change (∑l∈choices T k,choiceWeight p l*(orthGridEntropy (choiceConv P l) b a (h/M)-
    orthGridEntropy (choiceConv P l) b a h))≤orthGridEntropy R b a (h/M)-orthGridEntropy R b a h at H
  have hL:c≤∑l∈choices T k,choiceWeight p l*(orthGridEntropy (choiceConv P l) b a (h/M)-orthGridEntropy (choiceConv P l) b a h):=by
    calc
      _=∑l∈choices T k,choiceWeight p l*c:=by rw [←Finset.sum_mul,choiceWeight_mass T p (uniformSliceWeight_mass S hS f) k,one_mul]
      _≤_:=Finset.sum_le_sum fun l hl=>mul_le_mul_of_nonneg_left (hLocal l hl) (choiceWeight_nonneg p (uniformSliceWeight_nonneg S f) l hl)
  have hF:orthGridEntropy (repeatedProb (uniformProb S hS) k) b a (h/M)=orthGridEntropy R b a (h/M):=
    FinProbability.entropy_law_congr _ _ hLaw _
  have hC:orthGridEntropy (repeatedProb (uniformProb S hS) k) b a h=orthGridEntropy R b a h:=
    FinProbability.entropy_law_congr _ _ hLaw _
  rw [hF,hC]
  exact hL.trans H

end
end R339.CSWZ

end

/-! ## R339.CSWZUniformRankIncrement -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000
variable {I J E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma list_const_sum_le {A:Type*}(l:List A)(f:A→ℝ)(c:ℝ)(h:∀x∈l,c≤f x):
    (l.length:ℝ)*c≤(l.map f).sum:=by
  induction l with
  |nil=>simp
  |cons x l ih=>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
    have H:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    linarith [h x (List.mem_cons_self ..)]

lemma list_const_sum_eq {A:Type*}(l:List A)(f:A→ℝ)(c:ℝ)(h:∀x∈l,f x=c):
    (l.map f).sum=(l.length:ℝ)*c:=by
  induction l with
  |nil=>simp
  |cons x l ih=>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,
      h x (List.mem_cons_self ..),ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))]
    ring

/-- Actual finite uniform measure under repeated convolution.
The local conditions are geometric *input* data (pairwise
coarse/fine-cell diameter, minimum fine-cell probability and
robust affine dimension). No property of the output is assumed. -/
theorem uniform_rank_increment {d:ℕ}(hd:Module.finrank ℝ E=d)(M:ℕ)(hM:0<M)(hLog:1≤Real.log M)
    (V p:ℝ)(hV:0≤V)(hp:0<p):
    ∃u:ℕ,∃ρ:ℝ,0<ρ∧∀(S:Finset E)(hS:S.Nonempty)(f:E→I)(g:E→J)(k r:ℕ)(hr:r≤d)
    (D D' e w t:ℝ)(hD:0≤D)(hD':0≤D')(he:0≤e)(hw:0≤w)(ht:0<t),
    (∀x∈S,∀y∈S,f x=f y→‖x-y‖≤D)→
    (∀x∈S,∀y∈S,g x=g y→‖x-y‖≤D')→
    (∀i∈S.image f,∀x∈S.filter (fun y=>f y=i),w≤
      pushWeight (uniformSlice S f i).points (uniformSlice S f i).weights g (g x))→
    (∀i∈S.image f,∀W:Submodule ℝ E,Module.finrank ℝ W<r→∀c:E,
      ∃x∈S.filter (fun y=>f y=i),∀z∈W,D'+e≤‖x-(c+z)‖)→
    (k:ℝ)*(t*D)^2≤V→(k:ℝ)*(t*D)^3≤ρ→(d:ℝ)*p≤(k:ℝ)*w*(t*e)^2→
    ∀(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ),
      (r:ℝ)*(Real.log M-1)-2-2*Real.log ((2*d+3)^d:ℕ)≤
      orthGridEntropy (repeatedProb (uniformProb S hS) k) b a ((dyScale u/t)/M)-
      orthGridEntropy (repeatedProb (uniformProb S hS) k) b a (dyScale u/t):=by
  obtain ⟨u,ρ,hρ,H⟩:=array_local_rank_entropy_gain (I:=E) hd M hM hLog V p hV hp
  refine ⟨u,ρ,hρ,?_⟩
  intro S hS f g k r hr D D' e w t hD hD' he hw ht hCoarse hFine hMass hMin hL2 hL3 hTail b a
  let Q:=fun i=>uniformLocalSlice S f i D hD hCoarse
  let C:=fun i=>localScaledItem (Q i) t ht.le
  let I0:=S.image f
  apply uniform_repeated_conditional_gain S hS f k b a (div_pos (dyScale_pos u) ht) M hM
  intro l hl
  have hLen:l.length=k:=(mem_choices.mp hl).1
  have hLabels:∀i∈l,i∈I0:=(mem_choices.mp hl).2
  let L:=l.map Q
  let A:=l.map C
  have hEq:A=L.map fun P=>localScaledItem P t ht.le:=by simp [A,L,C,List.map_map,Function.comp_def]
  have hRadius:(A.map fun P=>P.radius^2).sum=(k:ℝ)*(t*D)^2:=by
    rw [show A.map (fun P=>P.radius^2)=l.map (fun i=>(C i).radius^2) by simp [A,List.map_map,Function.comp_def]]
    rw [list_const_sum_eq l (fun i=>(C i).radius^2) ((t*D)^2) (fun i hi=>rfl),hLen]
  have hRadius3:(A.map fun P=>P.radius^3).sum=(k:ℝ)*(t*D)^3:=by
    rw [show A.map (fun P=>P.radius^3)=l.map (fun i=>(C i).radius^3) by simp [A,List.map_map,Function.comp_def]]
    rw [list_const_sum_eq l (fun i=>(C i).radius^3) ((t*D)^3) (fun i hi=>rfl),hLen]
  have hRank:∀j:Fin d,j.val<r→p≤covEigen hd A j:=by
    intro j hj
    apply array_rank_from_tail hd A j p hp.le
    have hEach:∀i∈l,w*(t*e)^2≤∑x∈(C i).support,(C i).weights x*
        ‖(C i).centered x-basisHeadProjection (covBasis hd A) j.val ((C i).centered x)‖^2:=by
      intro i hi
      have hi0:=hLabels i hi
      apply finite_item_robust_tail (C i) g r (t*D') (t*e) w (by positivity) (by positivity) hw
      · intro x hx y hy hxy
        have hx':x∈S.filter (fun x=>f x=i):=by simpa [C,Q,localScaledItem,uniformLocalSlice,uniformSlice_points hi0] using hx
        have hy':y∈S.filter (fun x=>f x=i):=by simpa [C,Q,localScaledItem,uniformLocalSlice,uniformSlice_points hi0] using hy
        change ‖t•x-t•y‖≤t*D'
        rw [←smul_sub,norm_smul,Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_left (hFine x (Finset.mem_filter.mp hx').1 y (Finset.mem_filter.mp hy').1 hxy) ht.le
      · intro x hx
        have hx':x∈S.filter (fun x=>f x=i):=by simpa [C,Q,localScaledItem,uniformLocalSlice,uniformSlice_points hi0] using hx
        exact hMass i hi0 x hx'
      · intro W hW c
        obtain ⟨x,hx,hFar⟩:=hMin i hi0 W hW (t⁻¹•c)
        refine ⟨x,?_,?_⟩
        · simpa [C,Q,localScaledItem,uniformLocalSlice,uniformSlice_points hi0] using hx
        · intro z hz
          have Hz:=hFar (t⁻¹•z) (W.smul_mem _ hz)
          have hScale:t•(x-(t⁻¹•c+t⁻¹•z))=t•x-(c+z):=by
            rw [smul_sub,smul_add,smul_smul,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,one_smul]
          change t*D'+t*e≤‖t•x-(c+z)‖
          rw [←hScale,norm_smul,Real.norm_of_nonneg ht.le,←mul_add]
          exact mul_le_mul_of_nonneg_left Hz ht.le
      · exact hj
    have Hb:=list_const_sum_le l (fun i=>∑x∈(C i).support,(C i).weights x*
        ‖(C i).centered x-basisHeadProjection (covBasis hd A) j.val ((C i).centered x)‖^2) _ hEach
    rw [hLen] at Hb
    exact (by simpa [mul_assoc] using hTail : (d:ℝ)*p≤(k:ℝ)*(w*(t*e)^2)).trans (by simpa only [A,List.map_map,Function.comp_def] using Hb)
  have hF:orthGridEntropy (arrayFinite A) b (fun i=>t*a i-basisCoord b i (localArrayShift L t)) (dyScale u/M)=
      orthGridEntropy (choiceConv (uniformSlice S f) l) b a ((dyScale u/t)/M):=by
    rw [hEq,localScaledArray_entropy L t ht b a (div_pos (dyScale_pos u) (by exact_mod_cast hM : 0<(M:ℝ)))]
    have hScale:dyScale u/(M:ℝ)/t=(dyScale u/t)/M:=by ring
    rw [hScale]
    simp [choiceConv,L,Q,List.map_map,Function.comp_def,uniformLocalSlice]
  have hC:orthGridEntropy (arrayFinite A) b (fun i=>t*a i-basisCoord b i (localArrayShift L t)) (dyScale u)=
      orthGridEntropy (choiceConv (uniformSlice S f) l) b a (dyScale u/t):=by
    rw [hEq,localScaledArray_entropy L t ht b a (dyScale_pos _)]
    simp [choiceConv,L,Q,List.map_map,Function.comp_def,uniformLocalSlice]
  have H':=(H A (hRadius.trans_le hL2) (hRadius3.trans_le hL3) r hr hRank b
      (fun i=>t*a i-basisCoord b i (localArrayShift L t))
      (fun i=>t*a i-basisCoord b i (localArrayShift L t)))
  rwa [hF,hC] at H'

end
end R339.CSWZ

end

/-! ## R339.CSWZMultiscaleRankEntropy -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set Filter
open scoped Classical BigOperators ENNReal Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma FinProbability.points_nonempty (P:FinProbability E):P.points.Nonempty:=by
  by_contra! H
  have HM:=P.mass
  rw [H,Finset.sum_empty] at HM
  norm_num at HM

lemma FinProbability.partitionEntropy_nonneg (P:FinProbability E){I:Type*}(f:E→I):
    0≤partitionEntropy P.points P.weights f:=by
  exact shannon_nonneg _ _ (fun i hi=>pushWeight_nonneg _ _ _ P.nonneg i) ((pushWeight_sum _ _ _).trans P.mass)

lemma FinProbability.partitionEntropy_upper (P:FinProbability E){I:Type*}(f:E→I):
    partitionEntropy P.points P.weights f≤Real.log P.points.card:=by
  refine (shannon_support_bound _ (P.points_nonempty.image _) _ (fun i hi=>pushWeight_nonneg _ _ _ P.nonneg i)
    ((pushWeight_sum _ _ _).trans P.mass)).trans ?_
  exact Real.log_le_log (by exact_mod_cast (P.points_nonempty.image f).card_pos) (by exact_mod_cast Finset.card_image_le)

lemma sum_increment_telescope (H:ℕ→ℝ)(n:ℕ):
    (∑j∈Finset.range n,(H (j+1)-H j))=H n-H 0:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw [Finset.sum_range_succ,ih];ring

lemma dyadic_repeated_normalizer (K:ℕ):
    ((2^(2*K):ℕ):ℝ)*(dyScale K)^2=1:=by
  push_cast
  unfold dyScale
  rw [Nat.mul_comm 2 K,pow_mul,←mul_pow,←mul_pow]
  norm_num

lemma dyadic_rank_scale_eq (L i u q : ℕ) (hq : q ≤ i):
    dyScale u/(dyScale (u+L*q)/dyScale (L*i))=dyScale (L*(i-q)):=by
  have h1:dyScale (u+L*q)=dyScale u*dyScale (L*q):=dyScale_mul .. 
  have he:L*i=L*q+L*(i-q):=by rw [←Nat.mul_add,Nat.add_sub_of_le hq]
  have h2:dyScale (L*i)=dyScale (L*q)*dyScale (L*(i-q)):=by conv_lhs=>rw [he];exact dyScale_mul ..
  rw [h1,h2]
  field_simp [(dyScale_pos u).ne',(dyScale_pos (L*q)).ne',(dyScale_pos (L*(i-q))).ne'] <;> ring

lemma dyadic_fine_ratio (L i:ℕ):
    dyScale (L*i)/((2^L:ℕ):ℝ)=dyScale (L*(i+1)):=by
  rw [Nat.mul_succ,dyScale_mul]
  push_cast
  unfold dyScale
  rw [inv_pow]
  simp only [div_eq_mul_inv,inv_pow]

def rankError (d:ℕ):ℝ:=(d:ℝ)+2+2*Real.log ((2*d+3)^d:ℕ)
def rankCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ):E→Lattice d:=
  orthGridCode b (fun _=>0) (dyScale (L*i))

/-- Actual multiscale repeated-self-convolution entropy. For
every large block length L, one common repetition count k and
initial skip q work on an arbitrary genuine finite input tree
with geometric rank data at its occupied dyadic cells. -/
theorem multiscale_rank_entropy {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(L:ℕ)(hL:2≤L):
    ∃k q:ℕ,0<k∧∀(S:Finset E)(hS:S.Nonempty)(b:OrthonormalBasis (Fin d) ℝ E)(n:ℕ)(r:ℕ→ℕ)
    (hr:∀i<q+n,r i≤d),
    (∀i<q+n,∀z∈S.image (rankCode b L i),∀x∈S.filter (fun y=>rankCode b L i y=z),
      (dyScale L)^d≤pushWeight (uniformSlice S (rankCode b L i) z).points
        (uniformSlice S (rankCode b L i) z).weights (rankCode b L (i+1)) (rankCode b L (i+1) x))→
    (∀i<q+n,∀z∈S.image (rankCode b L i),∀W:Submodule ℝ E,Module.finrank ℝ W<r i→∀c:E,
      ∃x∈S.filter (fun y=>rankCode b L i y=z),∀v∈W,((d:ℝ)+1)*dyScale (L*(i+1))≤‖x-(c+v)‖)→
    (Real.log ((2^L:ℕ):ℝ))*∑j∈Finset.range n,(r (q+j):ℝ)≤
      Real.log (k • S).card+(n:ℝ)*rankError d:=by
  let M:ℕ:=2^L
  have hM:0<M:=by positivity
  have hMlog:Real.log (M:ℝ)=(L:ℝ)*Real.log 2:=by unfold M;push_cast;rw [Real.log_pow]
  have hLog:1≤Real.log (M:ℝ):=by
    rw [hMlog]
    have hL':(2:ℝ)≤L:=by exact_mod_cast hL
    nlinarith [Real.log_two_gt_d9]
  let p:ℝ:=(dyScale L)^(d+2)/d
  have hdR:0<(d:ℝ):=by exact_mod_cast hd0
  have hp:0<p:=by unfold p;exact div_pos (pow_pos (dyScale_pos L) _) hdR
  obtain ⟨u,ρ,hρ,H⟩:=uniform_rank_increment (I:=Lattice d) (J:=Lattice d) hd M hM hLog ((d:ℝ)^2) p (sq_nonneg _) hp
  have hlim:Tendsto dyScale atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨q,hq⟩:=eventually_atTop.mp (hlim.eventually (gt_mem_nhds (div_pos hρ (pow_pos hdR 3))))
  let K:=u+L*q
  let k:ℕ:=2^(2*K)
  have hk:0<k:=by positivity
  have hK:q≤K:=by unfold K;have hLq:=Nat.mul_le_mul_right q (show 1≤L by omega);simp only [one_mul] at hLq;omega
  have h3:(d:ℝ)^3*dyScale K≤ρ:=by
    have HH:dyScale K<ρ/(d:ℝ)^3:=hq K hK
    have H':dyScale K*(d:ℝ)^3<ρ:=(lt_div_iff₀ (pow_pos hdR 3)).mp HH
    linarith
  have hkNorm:(k:ℝ)*(dyScale K)^2=1:=dyadic_repeated_normalizer K
  refine ⟨k,q,hk,?_⟩
  intro S hS b n r hr hMass hMin
  let P:=repeatedProb (uniformProb S hS) k
  let Ent:=fun j:ℕ=>orthGridEntropy P b (fun _=>0) (dyScale (L*j))
  have hLocal:∀j∈Finset.range n,Real.log (M:ℝ)*(r (q+j):ℝ)≤Ent (j+1)-Ent j+rankError d:=by
    intro j hj
    let i:=q+j
    have hi:i<q+n:=by unfold i;exact Nat.add_lt_add_left (Finset.mem_range.mp hj) _
    let t:=dyScale K/dyScale (L*i)
    let D:ℝ:=(d:ℝ)*dyScale (L*i)
    let D':ℝ:=(d:ℝ)*dyScale (L*(i+1))
    let e:=dyScale (L*(i+1))
    have ht:0<t:=div_pos (dyScale_pos _) (dyScale_pos _)
    have he:0<e:=dyScale_pos _
    have hD:0≤D:=mul_nonneg hdR.le (dyScale_pos _).le
    have hD':0≤D':=mul_nonneg hdR.le (dyScale_pos _).le
    have hDB:t*D=(d:ℝ)*dyScale K:=by unfold t D;field_simp [(dyScale_pos (L*i)).ne'] <;> ring
    have heB:t*e=dyScale K*dyScale L:=by unfold t e;rw [Nat.mul_succ,dyScale_mul (L*i) L];field_simp [(dyScale_pos (L*i)).ne'] <;> ring
    have h2B:(k:ℝ)*(t*D)^2≤(d:ℝ)^2:=by rw [hDB];nlinarith [congrArg (fun x:ℝ=>x*(d:ℝ)^2) hkNorm]
    have h3B:(k:ℝ)*(t*D)^3≤ρ:=by
      rw [hDB]
      calc
        _=(k:ℝ)*(dyScale K)^2*((d:ℝ)^3*dyScale K):=by ring
        _≤ρ:=by rw [hkNorm,one_mul];exact h3
    have hTail:(d:ℝ)*p≤(k:ℝ)*(dyScale L)^d*(t*e)^2:=by
      rw [heB]
      unfold p
      apply le_of_eq
      calc
        _=(dyScale L)^(d+2):=by field_simp
        _=(k:ℝ)*(dyScale K)^2*(dyScale L)^(d+2):=by rw [hkNorm,one_mul]
        _=_:=by rw [pow_add];ring
    have HL:=H S hS (rankCode b L i) (rankCode b L (i+1)) k (r i) (hr i hi)
      D D' e ((dyScale L)^d) t hD hD' he.le (pow_nonneg (dyScale_pos L).le _) ht
      (fun x hx y hy h=>orthGrid_same_cell_norm b (fun _=>0) (dyScale_pos _) x y h)
      (fun x hx y hy h=>orthGrid_same_cell_norm b (fun _=>0) (dyScale_pos _) x y h)
      (hMass i hi)
      (fun z hz W hW c=>by
        obtain ⟨x,hx,Hx⟩:=hMin i hi z hz W hW c
        exact ⟨x,hx,fun v hv=>by unfold D' e;convert Hx v hv using 1 <;> ring⟩)
      h2B h3B hTail b (fun _=>0)
    have hOut:dyScale u/t=dyScale (L*j):=by
      unfold t K
      rw [dyadic_rank_scale_eq L i u q (by unfold i;omega)]
      have heq:i-q=j:=by unfold i;omega
      rw [heq]
    rw [hOut] at HL
    have hFineOut:dyScale (L*j)/(M:ℝ)=dyScale (L*(j+1)):=dyadic_fine_ratio L j
    rw [hFineOut] at HL
    have hr':(r i:ℝ)≤d:=by exact_mod_cast hr i hi
    unfold Ent rankError
    change _≤_ at HL
    linarith
  have hSum:=Finset.sum_le_sum hLocal
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_range,sum_increment_telescope] at hSum
  have hEn:Ent n≤Real.log (k • S).card:=by
    apply (P.partitionEntropy_upper _).trans_eq
    rw [show P.points=k • S from repeatedProb_points (uniformProb S hS) k]
  have h0:0≤Ent 0:=P.partitionEntropy_nonneg _
  exact by linarith

lemma log_repeated_sumset_le (S:Finset E)(hS:S.Nonempty)(k:ℕ)(σ:ℝ)(L n:ℕ)
    (hDouble:((S+S).card:ℝ)≤Real.exp (σ*(L*n:ℕ)*Real.log 2)*S.card):
    Real.log (k • S).card≤Real.log S.card+(k:ℝ)*σ*(L*n:ℕ)*Real.log 2:=by
  have HC:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have hK:0<((k • S).card:ℝ):=by
    have H: (k • S).Nonempty:=by
      induction k with
      |zero=>simp
      |succ k ih=>rw [succ_nsmul];exact ih.add hS
    exact_mod_cast H.card_pos
  have H:=Finset.pluennecke_ruzsa_inequality_nsmul_add hS S k
  have H':((k • S).card:ℝ)≤(((S+S).card:ℝ)/S.card)^k*S.card:=by
    have Hc:(((k • S).card:ℚ≥0):ℝ)≤(((((S+S).card:ℚ≥0)/S.card)^k*S.card:ℚ≥0):ℝ):=
      (NNRat.cast_strictMono (K:=ℝ)).monotone H
    simpa only [NNRat.cast_natCast,NNRat.cast_div,NNRat.cast_pow,NNRat.cast_mul] using Hc
  have hRat:((S+S).card:ℝ)/S.card≤Real.exp (σ*(L*n:ℕ)*Real.log 2):=(div_le_iff₀ HC).mpr hDouble
  have H'' : ((k • S).card:ℝ)≤(Real.exp (σ*(L*n:ℕ)*Real.log 2))^k*S.card:=
    H'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hRat _) HC.le)
  have Hlog:=Real.log_le_log hK H''
  rw [Real.log_mul (by positivity) HC.ne',Real.log_pow,Real.log_exp] at Hlog
  linarith

end
end R339.CSWZ

end

/-! ## R339.CSWZTubePacking -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
local instance (priority:=2000) {d r:ℕ}:DecidableEq (Lattice d×Lattice r):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma orthGrid_neighbor_of_norm {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)
    {h:ℝ}(hh:0<h)(x y:E)(C:ℕ)(hxy:‖x-y‖≤(C:ℝ)*h):
    orthGridCode b a h y∈gridNeighbors ((C:ℤ)+1) (orthGridCode b a h x):=by
  apply gridNeighbors_mem
  intro i
  have hCoord:|basisCoord b i x-basisCoord b i y|≤(C:ℝ)*h:=by
    rw [←map_sub]
    have H:|basisCoord b i (x-y)|≤‖x-y‖:=by
      change |inner ℝ (b i) (x-y)|≤_
      simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) (x-y)
    exact H.trans hxy
  have Hx:=orthGrid_coordinate_bounds b a hh x i
  have Hy:=orthGrid_coordinate_bounds b a hh y i
  rw [abs_le] at hCoord ⊢
  constructor
  · by_contra H
    have hBad:=lt_of_not_ge H
    have H':((orthGridCode b a h y i:ℤ):ℝ)+(C:ℝ)+2≤(orthGridCode b a h x i:ℝ):=by
      exact_mod_cast (show orthGridCode b a h y i+(C:ℤ)+2≤orthGridCode b a h x i by omega)
    nlinarith [mul_le_mul_of_nonneg_right H' hh.le,Hx.1,Hy.2,hCoord.2]
  · by_contra H
    have hBad:=lt_of_not_ge H
    have H':((orthGridCode b a h x i:ℤ):ℝ)+(C:ℝ)+2≤(orthGridCode b a h y i:ℝ):=by
      exact_mod_cast (show orthGridCode b a h x i+(C:ℤ)+2≤orthGridCode b a h y i by omega)
    nlinarith [mul_le_mul_of_nonneg_right H' hh.le,Hx.2,Hy.1,hCoord.1]

lemma orthGrid_code_card_diameter {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)
    {h:ℝ}(hh:0<h)(S:Finset E)(C:ℕ)(hDiam:∀x∈S,∀y∈S,‖x-y‖≤(C:ℝ)*h):
    (S.image (orthGridCode b a h)).card≤(2*C+3)^d:=by
  by_cases hS:S.Nonempty
  · obtain ⟨x,hx⟩:=hS
    have hSub:S.image (orthGridCode b a h)⊆gridNeighbors ((C:ℤ)+1) (orthGridCode b a h x):=by
      intro u hu
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
      exact orthGrid_neighbor_of_norm b a hh x y C (hDiam x hx y hy)
    have H:=Finset.card_le_card hSub
    rw [gridNeighbors_card (by positivity)] at H
    simpa [show (2*((C:ℤ)+1)+1).toNat=2*C+3 by omega] using H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

lemma norm_sub_le_three {x y z u:E}:
    ‖x-y‖≤‖x-z‖+‖z-u‖+‖u-y‖:=by
  calc
    _≤‖x-z‖+‖z-y‖:=by simpa [dist_eq_norm] using dist_triangle x z y
    _≤_:=by linarith [show ‖z-y‖≤‖z-u‖+‖u-y‖ by simpa [dist_eq_norm] using dist_triangle z u y]

/-- Genuine finite tube cover in an arbitrary affine subspace.
At scale h, a set of diameter D*h lying T*h from an affine
r-plane has at most O_d,T((D+1)^r) actual occupied native cells.
The proof covers orthogonal-plane coordinates and counts
the actual finite projection fibers. -/
theorem orthGrid_tube_bound {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)
    {h:ℝ}(hh:0<h)(S:Finset E)(D T:ℕ)(hDiam:∀x∈S,∀y∈S,‖x-y‖≤(D:ℝ)*h)
    (W:Submodule ℝ E)(c:E)(hTube:∀x∈S,∃z:W,‖x-(c+(z:E))‖≤(T:ℝ)*h):
    (S.image (orthGridCode b a h)).card≤
      (2*(D+2*T)+3)^(Module.finrank ℝ W)*(2*(2*T+Module.finrank ℝ W)+3)^d:=by
  let r:=Module.finrank ℝ W
  let bW:OrthonormalBasis (Fin r) ℝ W:=stdOrthonormalBasis ℝ W
  have hExist:∀x:E,∃z:W,x∈S→‖x-(c+(z:E))‖≤(T:ℝ)*h:=by
    intro x
    by_cases hx:x∈S
    · obtain ⟨z,hz⟩:=hTube x hx
      exact ⟨z,fun _=>hz⟩
    · exact ⟨0,fun H=>False.elim (hx H)⟩
  choose z hz using hExist
  let f:=orthGridCode b a h
  let g:=fun x:E=>orthGridCode bW (fun _=>0) h (z x)
  let F:=S.image (fun x=>(f x,g x))
  have hProjDiam:∀x∈S.image z,∀y∈S.image z,‖x-y‖≤((D+2*T:ℕ):ℝ)*h:=by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
    have H:‖(z x:E)-(z y:E)‖=‖(c+(z x:E))-(c+(z y:E))‖:=by congr 1;abel
    change ‖(z x:E)-(z y:E)‖≤_
    rw [H]
    have HH:=norm_sub_le_three (x:=c+(z x:E)) (z:=x) (u:=y) (y:=c+(z y:E))
    rw [norm_sub_rev (c+(z x:E)) x] at HH
    push_cast
    linarith [hz x hx,hz y hy,hDiam x hx y hy]
  have hG:(S.image g).card≤(2*(D+2*T)+3)^r:=by
    have he:S.image g=(S.image z).image (orthGridCode bW (fun _=>0) h):=by rw [Finset.image_image];rfl
    rw [he]
    exact orthGrid_code_card_diameter bW _ hh _ _ hProjDiam
  have hFiber:∀v∈S.image g,((F.filter fun p=>p.2=v).card)≤(2*(2*T+r)+3)^d:=by
    intro v hv
    let Q:=S.filter (fun x=>g x=v)
    have hEq:F.filter (fun p=>p.2=v)=Q.image (fun x=>(f x,g x)):=by
      ext p
      simp only [F,Q,Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,h⟩;exact ⟨x,⟨hx,h⟩,rfl⟩
      · rintro ⟨x,⟨hx,h⟩,rfl⟩;exact ⟨⟨x,hx,rfl⟩,h⟩
    have hRepr:∀x∈Q,(f x,g x)=(f x,v):=fun x hx=>by rw [(Finset.mem_filter.mp hx).2]
    have hCard:(Q.image (fun x=>(f x,g x))).card=(Q.image f).card:=by
      rw [Finset.image_congr hRepr,show Q.image (fun x=>(f x,v))=(Q.image f).image (fun u=>(u,v)) by rw [Finset.image_image];rfl,
        Finset.card_image_of_injective _ (fun u w h=>congrArg Prod.fst h)]
    have hQD:∀x∈Q,∀y∈Q,‖x-y‖≤((2*T+r:ℕ):ℝ)*h:=by
      intro x hx y hy
      have hxy:g x=g y:=(Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      have H:=orthGrid_same_cell_norm bW (fun _=>0) hh (z x) (z y) hxy
      change ‖(z x:E)-(z y:E)‖≤(r:ℝ)*h at H
      have H':‖(c+(z x:E))-(c+(z y:E))‖=‖(z x:E)-(z y:E)‖:=by congr 1;abel
      have HH:=norm_sub_le_three (x:=x) (z:=c+(z x:E)) (u:=c+(z y:E)) (y:=y)
      rw [H',norm_sub_rev (c+(z y:E)) y] at HH
      push_cast
      linarith [hz x (Finset.mem_filter.mp hx).1,hz y (Finset.mem_filter.mp hy).1]
    rw [hEq,hCard]
    exact orthGrid_code_card_diameter b a hh Q _ hQD
  have hF:F.card≤(S.image g).card*(2*(2*T+r)+3)^d:=by
    rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=S.image g) (fun p hp=>by
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
      exact Finset.mem_image_of_mem _ hx)]
    calc
      _≤∑v∈S.image g,(2*(2*T+r)+3)^d:=Finset.sum_le_sum hFiber
      _=_:=by simp
  have hNative:(S.image f).card≤F.card:=by
    rw [show S.image f=F.image Prod.fst by unfold F;rw [Finset.image_image];rfl]
    exact Finset.card_image_le
  exact hNative.trans (hF.trans (Nat.mul_le_mul_right _ hG))

end
end R339.CSWZ

end

/-! ## R339.CSWZLabelUniformTree -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def LabelUniformTree {A V:Type*}[DecidableEq A](F:ℕ→Finset A→V):(n:ℕ)→Finset (TreeWords A n)→Prop
  | 0,P=>P.Nonempty
  | n+1,P=>∃b:ℕ,0<b∧∃z:V,LabelUniformTree F n (parentWords P)∧
      (∀v∈parentWords P,(wordFiber P v).card=b)∧
      (∀v∈parentWords P,F n ((wordFiber P v).image (fun w=>w (Fin.last n)))=z)

lemma labelUniformTree_uniform {A V:Type*}[DecidableEq A](F:ℕ→Finset A→V){n:ℕ}{P:Finset (TreeWords A n)}
    (h:LabelUniformTree F n P):UniformTree n P:=by
  induction n with
  |zero=>exact h
  |succ n ih=>obtain ⟨b,hb,z,hPar,hFib,_⟩:=h;exact ⟨b,hb,ih hPar,hFib⟩

/-- Arbitrary finite-valued geometric labels on actual retained
child sets, uniformized backwards with the exact logarithmic
branching cost and one finite label factor per level.
This is Shmerkin Lemma 2.2 in a literal finite tree model. -/
theorem label_uniform_tree_extract {A V:Type*}[Fintype A][DecidableEq A][Fintype V][DecidableEq V](labelRule:ℕ→Finset A→V)(n:ℕ)(P:Finset (TreeWords A n))(hP:P.Nonempty):
    ∃Q⊆P,LabelUniformTree labelRule n Q∧P.card≤(2*(Nat.log 2 (Fintype.card A)+1)*Fintype.card V)^n*Q.card:=by
  induction n with
  |zero=>exact ⟨P,Finset.Subset.refl _,hP,by simp⟩
  |succ n ih=>
    let L:=Nat.log 2 (Fintype.card A)+1
    let bin:=fun w:TreeWords A (n+1)=>Nat.log 2 ((wordFiber P (Fin.init w)).card)
    let F:=fun j:ℕ=>P.filter fun w=>bin w=j
    have hBin:∀w∈P,bin w∈Finset.range L:=by
      intro w hw
      have hFib:0<(wordFiber P (Fin.init w)).card:=(wordFiber_nonempty (Finset.mem_image_of_mem _ hw)).card_pos
      have H:=wordFiber_card_le P (Fin.init w)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_log_le_self 2 hFib.ne').trans H)))
    have hL: (Finset.range L).Nonempty:=⟨0,Finset.mem_range.mpr (by dsimp [L];omega)⟩
    obtain ⟨j,hj,hMax⟩:=Finset.exists_max_image (Finset.range L) (fun j=>(F j).card) hL
    have hTotal:P.card≤L*(F j).card:=by
      calc
        _=∑l∈Finset.range L,(F l).card:=Finset.card_eq_sum_card_fiberwise hBin
        _≤∑l∈Finset.range L,(F j).card:=Finset.sum_le_sum fun l hl=>hMax l hl
        _=_:=by simp
    have hFj:(F j).Nonempty:=by
      apply Finset.card_pos.mp
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0,mul_zero] at hTotal
      exact (Nat.not_le_of_lt hP.card_pos) hTotal
    let Ppar:=parentWords (F j)
    have hPar:Ppar.Nonempty:=hFj.image _
    have hBounds:∀v∈Ppar,2^j≤(wordFiber P v).card∧(wordFiber P v).card<2^(j+1):=by
      intro v hv
      obtain ⟨w,hw,hv⟩:=Finset.mem_image.mp hv
      have hwP: w∈P:=(Finset.mem_filter.mp hw).1
      have hLog:Nat.log 2 ((wordFiber P (Fin.init w)).card)=j:=(Finset.mem_filter.mp hw).2
      have hFib:0<(wordFiber P (Fin.init w)).card:=(wordFiber_nonempty (Finset.mem_image_of_mem _ hwP)).card_pos
      rw [←hv,←hLog]
      exact ⟨Nat.pow_log_le_self 2 hFib.ne',Nat.lt_pow_succ_log_self (by norm_num) _⟩
    have hFjBound:(F j).card≤(2^(j+1))*Ppar.card:=by
      rw [wordFiber_card_sum]
      calc
        _≤∑v∈Ppar,2^(j+1):=Finset.sum_le_sum fun v hv=> (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hBounds v hv).2.le
        _=_:=by simp [Nat.mul_comm]
    have hChoose:∀v:TreeWords A n,∃S:Finset (TreeWords A (n+1)),v∈Ppar→S⊆wordFiber P v∧S.card=2^j:=by
      intro v
      by_cases hv:v∈Ppar
      · obtain ⟨S,hS,hCard⟩:=Finset.exists_subset_card_eq (hBounds v hv).1
        exact ⟨S,fun _=>⟨hS,hCard⟩⟩
      · exact ⟨∅,fun H=>(hv H).elim⟩
    choose S hS using hChoose
    let label:=fun v:TreeWords A n=>labelRule n ((S v).image (fun w=>w (Fin.last n)))
    let C:=fun z:V=>Ppar.filter (fun v=>label v=z)
    have hV:(Finset.univ:Finset V).Nonempty:=by obtain ⟨v,hv⟩:=hPar;exact ⟨label v,Finset.mem_univ _⟩
    obtain ⟨z,hz,hMaxZ⟩:=Finset.exists_max_image Finset.univ (fun z=>(C z).card) hV
    have hCover:Ppar.card≤Fintype.card V*(C z).card:=by
      calc
        _=∑y:V,(C y).card:=Finset.card_eq_sum_card_fiberwise (fun v hv=>Finset.mem_univ _)
        _≤∑_y:V,(C z).card:=Finset.sum_le_sum fun y hy=>hMaxZ y hy
        _=_:=by simp
    have hCN:(C z).Nonempty:=by
      apply Finset.card_pos.mp
      by_contra! H
      rw [Nat.eq_zero_of_le_zero H,mul_zero] at hCover
      exact (Nat.not_le_of_lt hPar.card_pos) hCover
    obtain ⟨U,hU,hUunif,hUbound⟩:=ih (C z) hCN
    have hUP:U⊆Ppar:=hU.trans (Finset.filter_subset _ _)
    have hULabel:∀v∈U,label v=z:=fun v hv=>(Finset.mem_filter.mp (hU hv)).2
    let Q:=U.biUnion S
    have hQP:Q⊆P:=fun w hw=>by
      obtain ⟨v,hv,hw⟩:=Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp ((hS v (hUP hv)).1 hw)).1
    have hParents:parentWords Q=U:=by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hw
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hS u (hUP hu)).1 hwS)).2
        rwa [hEq]
      · intro hv
        have hN:(S v).Nonempty:=Finset.card_pos.mp (by rw [(hS v (hUP hv)).2];positivity)
        obtain ⟨w,hw⟩:=hN
        exact Finset.mem_image.mpr ⟨w,Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hS v (hUP hv)).1 hw)).2⟩
    have hFibers:∀v∈U,wordFiber Q v=S v:=by
      intro v hv
      ext w
      constructor
      · intro hw
        obtain ⟨hwQ,hParEq⟩:=Finset.mem_filter.mp hw
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hwQ
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hS u (hUP hu)).1 hwS)).2
        rwa [←hParEq, hEq]
      · intro hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hS v (hUP hv)).1 hw)).2⟩
    have hUnif:LabelUniformTree labelRule (n+1) Q:=by
      refine ⟨2^j,by positivity,z,?_,?_,?_⟩
      · rwa [hParents]
      · rw [hParents]
        intro v hv
        rw [hFibers v hv,(hS v (hUP hv)).2]
      · rw [hParents]
        intro v hv
        rw [hFibers v hv]
        exact hULabel v hv
    have hQcard:Q.card=U.card*2^j:=by
      rw [wordFiber_card_sum,hParents,Finset.sum_congr rfl (fun v hv=>by rw [hFibers v hv,(hS v (hUP hv)).2])]
      simp
    refine ⟨Q,hQP,hUnif,?_⟩
    calc
      _≤L*(F j).card:=hTotal
      _≤L*(2^(j+1)*Ppar.card):=Nat.mul_le_mul_left _ hFjBound
      _≤L*(2^(j+1)*(Fintype.card V*(C z).card)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCover)
      _≤L*(2^(j+1)*(Fintype.card V*((2*L*Fintype.card V)^n*U.card))):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUbound))
      _=(2*L*Fintype.card V)^(n+1)*Q.card:=by rw [pow_succ 2,pow_succ (2*L*Fintype.card V),hQcard];ring
end
end R339.CSWZ

end

/-! ## R339.CSWZDigitRank -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def framePoint {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:Fin d→ℝ):E:=b.repr.symm (WithLp.toLp 2 x)
lemma framePoint_coord {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:Fin d→ℝ)(i:Fin d):
    basisCoord b i (framePoint b x)=x i:=by rw [basisCoord_repr,framePoint,b.repr.apply_symm_apply]
lemma framePoint_injective {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):Function.Injective (framePoint b):=by
  intro x y h
  funext i
  rw [←framePoint_coord b x i,←framePoint_coord b y i,h]
lemma framePoint_add {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x y:Fin d→ℝ):
    framePoint b (x+y)=framePoint b x+framePoint b y:=by
  simp only [framePoint,WithLp.toLp_add,map_add]
lemma framePoint_smul {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(t:ℝ)(x:Fin d→ℝ):
    framePoint b (t•x)=t•framePoint b x:=by
  simp only [framePoint,WithLp.toLp_smul,map_smul]

def digitPoint {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x:CubeAlphabet L d):E:=
  framePoint b (fun i=>(x i).val*dyScale L)

lemma digitCoord {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x:CubeAlphabet L d)(i:Fin d):
    basisCoord b i (digitPoint b L x)=((x i).val:ℝ)*dyScale L:=framePoint_coord b _ i

lemma digitPoint_coord_half {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x:CubeAlphabet L d)(i:Fin d):
    0≤basisCoord b i (digitPoint b L x)∧basisCoord b i (digitPoint b L x)<1:=by
  rw [digitCoord]
  have H:((x i).val:ℝ)<(2:ℝ)^L:=by exact_mod_cast (x i).isLt
  have he:(2:ℝ)^L*dyScale L=1:=by unfold dyScale;rw [←mul_pow];norm_num
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (dyScale_pos L).le,(mul_lt_mul_of_pos_right H (dyScale_pos L)).trans_eq he⟩
lemma digitPoint_gridCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x:CubeAlphabet L d):
    orthGridCode b (fun _=>0) (dyScale L) (digitPoint b L x)=fun i=>((x i).val:ℤ):=by
  funext i
  unfold orthGridCode
  rw [digitCoord,sub_zero,mul_div_cancel_right₀ _ (dyScale_pos L).ne',Int.floor_natCast]
lemma digitPoint_injective {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ):Function.Injective (digitPoint b L):=by
  intro x y h
  funext i
  apply Fin.ext
  have H:=congrArg (fun z=>orthGridCode b (fun _=>0) (dyScale L) z i) h
  change orthGridCode b (fun _=>0) (dyScale L) (digitPoint b L x) i=orthGridCode b (fun _=>0) (dyScale L) (digitPoint b L y) i at H
  rw [digitPoint_gridCode,digitPoint_gridCode] at H
  change ((x i).val:ℤ)=((y i).val:ℤ) at H
  exact_mod_cast H
lemma digitPoint_diameter {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x y:CubeAlphabet L d):
    ‖digitPoint b L x-digitPoint b L y‖≤(d:ℝ):=by
  refine (basis_norm_le_sum b _).trans ?_
  have H:∀i:Fin d,|basisCoord b i (digitPoint b L x-digitPoint b L y)|≤1:=by
    intro i
    rw [map_sub,abs_le]
    have hx:=digitPoint_coord_half b L x i
    have hy:=digitPoint_coord_half b L y i
    constructor <;> linarith
  calc
    _≤∑i:Fin d,(1:ℝ):=Finset.sum_le_sum (fun i _=>H i)
    _=_:=by simp

def digitTube {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d))(r:ℕ):Prop:=
  ∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧∃c:E,∀x∈S,∃z:W,
    ‖digitPoint b L x-(c+(z:E))‖≤((2*d+1:ℕ):ℝ)*dyScale L

lemma digitTube_full {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d)):
    digitTube b L S d:=by
  refine ⟨⊤,by simp [hd],0,?_⟩
  intro x hx
  exact ⟨⟨digitPoint b L x,Submodule.mem_top⟩,by simp;exact mul_nonneg (by positivity) (dyScale_pos L).le⟩

def digitRank {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d)):ℕ:=
  Nat.find (show ∃r,digitTube b L S r from ⟨d,digitTube_full hd b L S⟩)
lemma digitRank_le {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d)):
    digitRank hd b L S≤d:=Nat.find_min' _ (digitTube_full hd b L S)
lemma digitRank_tube {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d)):
    digitTube b L S (digitRank hd b L S):=Nat.find_spec _
lemma digitRank_far {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d))
    (W:Submodule ℝ E)(hW:Module.finrank ℝ W<digitRank hd b L S)(c:E):
    ∃x∈S,∀z:W,((2*d+1:ℕ):ℝ)*dyScale L<‖digitPoint b L x-(c+(z:E))‖:=by
  by_contra! H
  have hTube:digitTube b L S (Module.finrank ℝ W):=⟨W,le_rfl,c,H⟩
  have hMin:digitRank hd b L S≤Module.finrank ℝ W:=Nat.find_min' _ hTube
  omega

def digitRankLabel {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)
    (_:ℕ)(S:Finset (CubeAlphabet L d)):Fin (d+1):=
  ⟨digitRank hd b L S,Nat.lt_succ_of_le (digitRank_le hd b L S)⟩

def digitRankConstant (d:ℕ):ℕ:=(2*d+4*(2*d+1)+3)^d*(2*(2*(2*d+1)+d)+3)^d

/-- Rank upper count for an actual digit set. The constant is
independent of the block length. -/
theorem digitRank_card_upper {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)
    (S:Finset (CubeAlphabet L d)):
    S.card≤digitRankConstant d*(2^L)^(digitRank hd b L S):=by
  obtain ⟨W,hW,c,hTube⟩:=digitRank_tube hd b L S
  let M:ℕ:=2^L
  let T:ℕ:=2*d+1
  let r:=Module.finrank ℝ W
  let P:=S.image (digitPoint b L)
  have hR:r≤digitRank hd b L S:=hW
  have hRd:r≤d:=hR.trans (digitRank_le hd b L S)
  have hPdiam:∀x∈P,∀y∈P,‖x-y‖≤((d*M:ℕ):ℝ)*dyScale L:=by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
    have he:(M:ℝ)*dyScale L=1:=by unfold M;push_cast;unfold dyScale;rw [←mul_pow];norm_num
    push_cast
    rw [mul_assoc,he,mul_one]
    exact digitPoint_diameter b L u v
  have hPT:∀x∈P,∃z:W,‖x-(c+(z:E))‖≤(T:ℝ)*dyScale L:=by
    intro x hx
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    exact hTube u hu
  have H:=orthGrid_tube_bound b (fun _=>0) (dyScale_pos L) P (d*M) T hPdiam W c hPT
  have hCard:(P.image (orthGridCode b (fun _=>0) (dyScale L))).card=S.card:=by
    unfold P
    rw [Finset.image_image,Finset.card_image_of_injective]
    intro x y h
    funext i
    apply Fin.ext
    have H:=congrFun h i
    simp only [Function.comp_def,digitPoint_gridCode] at H
    exact_mod_cast H
  rw [hCard] at H
  have hM:1≤M:=Nat.succ_le_of_lt (by unfold M;positivity)
  have hBase:2*(d*M+2*T)+3≤(2*d+4*T+3)*M:=by
    have H:=Nat.mul_le_mul_left (4*T+3) hM
    simp only [Nat.mul_one] at H
    nlinarith
  have hA: (2*(d*M+2*T)+3)^r≤(2*d+4*T+3)^d*M^(digitRank hd b L S):=by
    calc
      _≤((2*d+4*T+3)*M)^r:=Nat.pow_le_pow_left hBase _
      _=(2*d+4*T+3)^r*M^r:=mul_pow .. 
      _≤_:=Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hRd) (Nat.pow_le_pow_right (by positivity) hR)
  have hB:(2*(2*T+r)+3)^d≤(2*(2*T+d)+3)^d:=Nat.pow_le_pow_left (by omega) _
  change S.card≤digitRankConstant d*M^(digitRank hd b L S)
  calc
    _≤_:=H
    _≤_:=Nat.mul_le_mul hA hB
    _=_:=by unfold digitRankConstant T;ring

end
end R339.CSWZ

end

/-! ## R339.CSWZRankTreeGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma framePoint_cube_succ {d L:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(n:ℕ)
    (w:TreeWords (CubeAlphabet L d) (n+1)):
    framePoint b (cubePoint (n+1) w)=framePoint b (cubePoint n (Fin.init w))+
      baseScale L n • digitPoint b L (w (Fin.last n)):=by
  apply b.repr.injective
  ext i
  have H:baseScale L (n+1)=baseScale L n*dyScale L:=by unfold baseScale;rw [Nat.mul_succ,dyScale_mul]
  have H':(2:ℝ)^L*baseScale L (n+1)=baseScale L n:=baseScale_succ_mul L n
  simp only [←basisCoord_repr]
  rw [map_add,map_smul,smul_eq_mul,framePoint_coord,framePoint_coord,digitCoord]
  unfold cubePoint
  rw [cubeAddress]
  push_cast
  nlinarith

lemma norm_affine_scale {s:ℝ}(hs:0< s)(u x c:E)(z:E):
    ‖(u+s•x)-(u+s•c+s•z)‖=s*‖x-(c+z)‖:=by
  rw [show (u+s•x)-(u+s•c+s•z)=s•(x-(c+z)) by rw [smul_sub,smul_add];abel,norm_smul,Real.norm_of_nonneg hs.le]

lemma wordFiber_digits_card {L d n:ℕ}(P:Finset (TreeWords (CubeAlphabet L d) (n+1)))(v:TreeWords (CubeAlphabet L d) n):
    ((wordFiber P v).image (fun w=>w (Fin.last n))).card=(wordFiber P v).card:=by
  apply Finset.card_image_of_injOn
  intro w hw z hz h
  have he:Fin.init w=Fin.init z:=((Finset.mem_filter.mp hw).2).trans (Finset.mem_filter.mp hz).2.symm
  change w (Fin.last n)=z (Fin.last n) at h
  rw [←Fin.snoc_init_self w,←Fin.snoc_init_self z,he,h]

def rankChildGeometry {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(P:Finset (Param d))(u:Param d)(r:ℕ):Prop:=
  (∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧∃c:E,
    ∀x∈cubeChildren L i (cubeParent L (i+1) P) u,∃z:W,
      ‖framePoint b x-(c+(z:E))‖≤((2*d+1:ℕ):ℝ)*baseScale L (i+1))∧
  (∀W:Submodule ℝ E,Module.finrank ℝ W<r→∀c:E,
    ∃x∈cubeChildren L i (cubeParent L (i+1) P) u,∀z:W,
      ((2*d+1:ℕ):ℝ)*baseScale L (i+1)<‖framePoint b x-(c+(z:E))‖)

def rankTreeData {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L n:ℕ)(P:Finset (Param d))(r R:ℕ→ℕ):Prop:=
  CubeUniform L n P∧∀i<n,r i≤d∧0<R i∧R i≤(2^L)^d∧R i≤digitRankConstant d*(2^L)^(r i)∧
    ∀u∈cubeParent L i P,(cubeChildren L i (cubeParent L (i+1) P) u).card=R i∧rankChildGeometry b L i P u (r i)

lemma rankChild_last {d L:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(n:ℕ)
    (P:Finset (TreeWords (CubeAlphabet L d) (n+1)))(v:TreeWords (CubeAlphabet L d) n):
    rankChildGeometry b L n (P.image (cubePoint (n+1))) (cubePoint n v)
      (digitRank hd b L ((wordFiber P v).image (fun w=>w (Fin.last n)))):=by
  let S:=(wordFiber P v).image (fun w=>w (Fin.last n))
  let s:=baseScale L n
  let r:=digitRank hd b L S
  have hs:0< s:=baseScale_pos L n
  have hScale:baseScale L (n+1)=s*dyScale L:=by unfold s baseScale;rw [Nat.mul_succ,dyScale_mul]
  have hPgrid:GridPoints (baseScale L (n+1)) (P.image (cubePoint (n+1))):=by
    intro x hx
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
    exact cubePoint_grid _ w
  unfold rankChildGeometry
  rw [cubeParent_id hPgrid,cubeChildren_image_eq]
  change (∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧_)∧_
  constructor
  · obtain ⟨W,hW,c,hTube⟩:=digitRank_tube hd b L S
    refine ⟨W,hW,framePoint b (cubePoint n v)+s•c,?_⟩
    intro x hx
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
    have hDigit:w (Fin.last n)∈S:=Finset.mem_image_of_mem _ hw
    obtain ⟨z,hz⟩:=hTube (w (Fin.last n)) hDigit
    refine ⟨s•z,?_⟩
    have hV:Fin.init w=v:=(Finset.mem_filter.mp hw).2
    rw [framePoint_cube_succ,hV]
    change ‖(framePoint b (cubePoint n v)+s•digitPoint b L (w (Fin.last n)))-(framePoint b (cubePoint n v)+s•c+s•(z:E))‖≤_
    rw [norm_affine_scale hs,hScale,←mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hz hs.le]
  · intro W hW c
    let u:=framePoint b (cubePoint n v)
    let c':=s⁻¹•(c-u)
    obtain ⟨x,hx,hFar⟩:=digitRank_far hd b L S W hW c'
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
    refine ⟨cubePoint (n+1) w,Finset.mem_image_of_mem _ hw,?_⟩
    intro z
    have hV:Fin.init w=v:=(Finset.mem_filter.mp hw).2
    have hF:=hFar (s⁻¹•z)
    have he:u+s•c'=c:=by unfold c';rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul];abel
    have hz:s•((s⁻¹•z:W):E)=(z:E):=by change s•(s⁻¹•(z:E))=(z:E);rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    rw [framePoint_cube_succ,hV]
    change _<‖(u+s•digitPoint b L (w (Fin.last n)))-(c+(z:E))‖
    rw [←he,←hz, norm_affine_scale hs,hScale]
    nlinarith [mul_lt_mul_of_pos_left hF hs]

/-- Actual rank geometry of every retained level of a labelled
uniform digit tree. Includes both genuine tube containment and
the strict witness outside all lower-dimensional affine planes. -/
theorem rankTree_of_labelUniform {d L n:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (TreeWords (CubeAlphabet L d) n))(h:LabelUniformTree (digitRankLabel hd b L) n P):
    ∃r R:ℕ→ℕ,rankTreeData b L n (P.image (cubePoint n)) r R:=by
  have hUniform:=cubeUniform_of_uniformTree (labelUniformTree_uniform _ h)
  induction n with
  |zero=>exact ⟨fun _=>0,fun _=>0,hUniform,by simp⟩
  |succ n ih=>
    obtain ⟨R0,hR0,z,hPar,hFib,hLab⟩:=h
    have hUP:=cubeUniform_of_uniformTree (labelUniformTree_uniform _ hPar)
    obtain ⟨r,R,hData⟩:=ih (parentWords P) hPar hUP
    let r':ℕ→ℕ:=fun i=>if i=n then z.val else r i
    let R':ℕ→ℕ:=fun i=>if i=n then R0 else R i
    refine ⟨r',R',hUniform,?_⟩
    intro i hi
    by_cases he:i=n
    · subst i
      simp only [r',R',↓reduceIte]
      have hPgrid:GridPoints (baseScale L (n+1)) (P.image (cubePoint (n+1))):=by
        intro x hx
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
        exact cubePoint_grid _ w
      have hB:∀v∈parentWords P,R0≤(2^L)^d∧R0≤digitRankConstant d*(2^L)^z.val:=by
        intro v hv
        have heq:digitRank hd b L ((wordFiber P v).image (fun w=>w (Fin.last n)))=z.val:=congrArg Fin.val (hLab v hv)
        have H:=digitRank_card_upper hd b L ((wordFiber P v).image (fun w=>w (Fin.last n)))
        rw [wordFiber_digits_card,hFib v hv,heq] at H
        have H':(wordFiber P v).card≤Fintype.card (CubeAlphabet L d):=wordFiber_card_le P v
        rw [hFib v hv] at H'
        have hA:Fintype.card (CubeAlphabet L d)=(2^L)^d:=by simp [CubeAlphabet,Fintype.card_fun]
        exact ⟨by rwa [hA] at H',H⟩
      obtain ⟨v,hv⟩:=uniformTree_nonempty (labelUniformTree_uniform _ hPar)
      refine ⟨Nat.le_of_lt_succ z.isLt,hR0,(hB v hv).1,(hB v hv).2,?_⟩
      intro u hu
      rw [cubeParent_image_eq] at hu
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
      refine ⟨?_,?_⟩
      · rw [cubeParent_id hPgrid,cubeChildren_image_eq,Finset.card_image_of_injective _ (cubePoint_inj _),hFib w hw]
      · have H:=rankChild_last hd b n P w
        have heq:digitRank hd b L ((wordFiber P w).image (fun w=>w (Fin.last n)))=z.val:=congrArg Fin.val (hLab w hw)
        rwa [heq] at H
    · have hi':i<n:=by omega
      simp only [r',R',if_neg he]
      obtain ⟨hr,Hp,hBound,hBound',H⟩:=hData.2 i hi'
      refine ⟨hr,Hp,hBound,hBound',?_⟩
      have hParEq:cubeParent L n (P.image (cubePoint (n+1)))=(parentWords P).image (cubePoint n):=cubeParent_image_eq P
      rw [←hParEq,cubeParent_nested hi'.le] at H
      intro u hu
      have H':=H u hu
      rw [cubeParent_nested (by omega:i+1≤n)] at H'
      refine ⟨H'.1,?_⟩
      unfold rankChildGeometry at H' ⊢
      rw [cubeParent_nested (by omega:i+1≤n)] at H'
      exact H'.2

end
end R339.CSWZ

end

/-! ## R339.CSWZRankTreeEntropyInput -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma rankCode_framePoint {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(x:Param d):
    rankCode b L i (framePoint b x)=gridIndex (baseScale L i) x:=by
  funext j
  unfold rankCode orthGridCode baseScale gridIndex
  rw [framePoint_coord,sub_zero]

lemma framePoint_filter_rankCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(P:Finset (Param d))(z:Lattice d):
    (P.image (framePoint b)).filter (fun x=>rankCode b L i x=z)=
    (P.filter (fun x=>gridIndex (baseScale L i) x=z)).image (framePoint b):=by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hz⟩
    exact ⟨y,⟨hy,(rankCode_framePoint b L i y).symm.trans hz⟩,rfl⟩
  · rintro ⟨y,⟨hy,hz⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,(rankCode_framePoint b L i y).trans hz⟩

lemma rankCode_occupied {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(P:Finset (Param d))(z:Lattice d)
    (hz:z∈(P.image (framePoint b)).image (rankCode b L i)):
    gridCenter (baseScale L i) z∈cubeParent L i P:=by
  obtain ⟨x,hx,hz⟩:=Finset.mem_image.mp hz
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
  rw [rankCode_framePoint] at hz
  exact Finset.mem_image.mpr ⟨y,hy,congrArg (gridCenter (baseScale L i)) hz⟩

lemma rankCode_frame_fiber_card {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(i:ℕ)(P:Finset (Param d))
    (hPg:GridPoints (baseScale L n) P)(z:Lattice d):
    ((P.image (framePoint b)).filter (fun x=>rankCode b L i x=z)).card=
      (descendants L i n P (gridCenter (baseScale L i) z)).card:=by
  rw [framePoint_filter_rankCode,Finset.card_image_of_injective _ (framePoint_injective b),
    desc_eq_filter_grid,cubeParent_id hPg]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right fun _=>(gridCell_iff (baseScale_pos L i) x z).symm

lemma rankCode_parent {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(x:E):
    rankCode b L i x=codeGridParent (2^L) (rankCode b L (i+1) x):=by
  unfold rankCode
  rw [←dyadic_fine_ratio L i]
  exact orthGrid_parent_code b (fun _=>0) (dyScale_pos _) (2^L) (by positivity) x

lemma cube_rankTree_step_card {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(h:rankTreeData b L n P r R){i:ℕ}(hi:i<n):
    (cubeParent L (i+1) P).card=(cubeParent L i P).card*R i:=by
  rw [cubeChildren_card_sum L i,cubeParent_nested (Nat.le_succ i)]
  rw [Finset.sum_congr rfl (fun u hu=>((h.2 i hi).2.2.2.2 u hu).1)]
  simp

theorem rankTree_mass_input {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)(h:rankTreeData b L n P r R):
    ∀i<n,∀z∈(P.image (framePoint b)).image (rankCode b L i),
    ∀x∈(P.image (framePoint b)).filter (fun y=>rankCode b L i y=z),
      (dyScale L)^d≤pushWeight (uniformSlice (P.image (framePoint b)) (rankCode b L i) z).points
        (uniformSlice (P.image (framePoint b)) (rankCode b L i) z).weights (rankCode b L (i+1)) (rankCode b L (i+1) x):=by
  intro i hi z hz x hx
  let S:=P.image (framePoint b)
  let y:=rankCode b L (i+1) x
  have hX:x∈S:=(Finset.mem_filter.mp hx).1
  have hXZ:rankCode b L i x=z:=(Finset.mem_filter.mp hx).2
  have hY:y∈S.image (rankCode b L (i+1)):=Finset.mem_image_of_mem _ hX
  have hzP:=rankCode_occupied b L i P z hz
  have hyP:=rankCode_occupied b L (i+1) P y hY
  have hNested:(S.filter (fun w=>rankCode b L i w=z)).filter (fun w=>rankCode b L (i+1) w=y)=
      S.filter (fun w=>rankCode b L (i+1) w=y):=by
    ext w
    simp only [Finset.mem_filter,and_assoc,and_congr_right_iff]
    intro hw
    refine ⟨And.right,fun H=>⟨?_,H⟩⟩
    rw [rankCode_parent b L i w,H,show y=rankCode b L (i+1) x from rfl,←rankCode_parent b L i x]
    exact hXZ
  rw [uniformSlice_child_mass hz]
  change _≤(((S.filter (fun w=>rankCode b L i w=z)).filter (fun w=>rankCode b L (i+1) w=y)).card:ℝ)/
    (S.filter (fun w=>rankCode b L i w=z)).card
  rw [hNested,rankCode_frame_fiber_card b (i+1) P hPg,rankCode_frame_fiber_card b i P hPg]
  rw [descendant_ratio hPg h.1 (by omega:i+1≤n) le_rfl hyP,descendant_ratio hPg h.1 hi.le le_rfl hzP]
  have hStep:=cube_rankTree_step_card b h hi
  have hP:=cubeUniform_nonempty h.1
  have hc:0<((cubeParent L i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  have hc':0<((cubeParent L (i+1) P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i+1)
  have hd:0<((cubeParent L n P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=n)
  have hR:0<(R i:ℝ):=by exact_mod_cast (h.2 i hi).2.1
  have H:((cubeParent L (i+1) P).card:ℝ)=(cubeParent L i P).card*(R i:ℝ):=by exact_mod_cast hStep
  rw [H]
  have he:(((cubeParent L n P).card:ℝ)/((cubeParent L i P).card*(R i:ℝ)))/(((cubeParent L n P).card:ℝ)/(cubeParent L i P).card)=(R i:ℝ)⁻¹:=by field_simp <;> ring
  rw [he]
  have hBase:((2^L:ℕ):ℝ)*dyScale L=1:=by push_cast;unfold dyScale;rw [←mul_pow];norm_num
  have hPow:((((2^L:ℕ)^d:ℕ):ℝ))*(dyScale L)^d=1:=by
    push_cast at hBase ⊢
    rw [←mul_pow,hBase,one_pow]
  have hPow':(dyScale L)^d=((((2^L:ℕ)^d:ℕ):ℝ))⁻¹:=by
    field_simp
    push_cast at hPow
    simpa [mul_comm] using hPow
  rw [hPow']
  exact (inv_le_inv₀ (by positivity) hR).mpr (by exact_mod_cast (h.2 i hi).2.2.1)

theorem rankTree_far_input {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(h:rankTreeData b L n P r R):
    ∀i<n,∀z∈(P.image (framePoint b)).image (rankCode b L i),
    ∀W:Submodule ℝ E,Module.finrank ℝ W<r i→∀c:E,
      ∃x∈(P.image (framePoint b)).filter (fun y=>rankCode b L i y=z),∀v∈W,
        ((d:ℝ)+1)*dyScale (L*(i+1))≤‖x-(c+v)‖:=by
  intro i hi z hz W hW c
  let u:=gridCenter (baseScale L i) z
  have hu:u∈cubeParent L i P:=rankCode_occupied b L i P z hz
  obtain ⟨x,hx,hFar⟩:=((h.2 i hi).2.2.2.2 u hu).2.2 W hW c
  have hxI:x∈cubeParent L (i+1) P:=(Finset.mem_filter.mp hx).1
  have hxU:snap (baseScale L i) x=u:=(Finset.mem_filter.mp hx).2
  obtain ⟨y,hy,hyX⟩:=Finset.mem_image.mp hxI
  have hyU:snap (baseScale L i) y=u:=by rw [←snap_base_nested (Nat.le_succ i) y,hyX,hxU]
  have hyCode:gridIndex (baseScale L i) y=z:=gridCenter_injective (baseScale_pos L i) hyU
  refine ⟨framePoint b y,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy,(rankCode_framePoint b L i y).trans hyCode⟩,?_⟩
  intro v hv
  have hFine:gridIndex (baseScale L (i+1)) x=gridIndex (baseScale L (i+1)) y:=by
    rw [←hyX]
    unfold snap
    exact R339.Frostman.gridIndex_center (baseScale_pos L (i+1)) _
  have hNorm:=orthGrid_same_cell_norm b (fun _=>0) (baseScale_pos L (i+1)) (framePoint b x) (framePoint b y)
    (by exact (rankCode_framePoint b L (i+1) x).trans (hFine.trans (rankCode_framePoint b L (i+1) y).symm))
  have hTriangle:‖framePoint b x-(c+v)‖≤‖framePoint b x-framePoint b y‖+‖framePoint b y-(c+v)‖:=by
    simpa [dist_eq_norm] using dist_triangle (framePoint b x) (framePoint b y) (c+v)
  have H:=hFar (⟨v,hv⟩:W)
  change ((2*d+1:ℕ):ℝ)*baseScale L (i+1)<‖framePoint b x-(c+v)‖ at H
  change ((d:ℝ)+1)*baseScale L (i+1)≤‖framePoint b y-(c+v)‖
  push_cast at H
  linarith

end
end R339.CSWZ

end
