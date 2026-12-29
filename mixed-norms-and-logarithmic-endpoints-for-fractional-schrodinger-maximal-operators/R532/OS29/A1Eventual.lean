module
public import R532.OS29.NatProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532.OS29
open Set Finset Filter Asymptotics
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem delta_rpow (n:ℕ)(x:ℝ):(delta n)^x=(2:ℝ)^(-x*n):=by
  unfold delta
  rw [←Real.rpow_intCast,←Real.rpow_mul (by norm_num)]
  push_cast
  congr 1
  ring

theorem delta_rpow_nat_pow (n k:ℕ)(x:ℝ):((delta n)^x)^k=(delta n)^(x*k):=by
  rw [←Real.rpow_natCast,←Real.rpow_mul (delta_pos n).le]

theorem dyadic_poly_eventual {η:ℝ}(hη:0<η)(C:ℝ)(hC:0≤C)(k:ℕ):
    ∃n₀:ℕ,∀n≥n₀,C*((n:ℝ)+3)^k≤(delta n)^(-η):=by
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hE:=isLittleO_pow_exp_pos_mul_atTop k (mul_pos hlog hη)
  have hPos:0<C*4^k+1:=by positivity
  have hε:0<1/(C*4^k+1):=by positivity
  obtain ⟨x,hx⟩:=eventually_atTop.1 (hE.bound hε)
  obtain ⟨n₀,hn₀⟩:=exists_nat_gt (max x 1)
  refine ⟨n₀,?_⟩
  intro n hn
  have hN:(n₀:ℝ)≤n:=by exact_mod_cast hn
  have hn1:1≤(n:ℝ):=(le_max_right _ _).trans (hn₀.le.trans hN)
  have hx':x≤(n:ℝ):=(le_max_left _ _).trans (hn₀.le.trans hN)
  have H:=hx n hx'
  rw [Real.norm_of_nonneg (by positivity : 0≤(n:ℝ)^k),
      Real.norm_of_nonneg (Real.exp_pos _).le] at H
  have hBound:(n:ℝ)+3≤4*n:=by linarith
  have hB:=pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+3) hBound k
  have hE':Real.exp ((Real.log 2*η)*(n:ℝ))=(delta n)^(-η):=by
    rw [delta_rpow,Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  have H':(C*4^k+1)*(n:ℝ)^k≤Real.exp ((Real.log 2*η)*(n:ℝ)):=by
    have h':=mul_le_mul_of_nonneg_left H hPos.le
    exact h'.trans_eq (by field_simp [hPos.ne'] <;> ring)
  calc
    _≤C*(4*(n:ℝ))^k:=mul_le_mul_of_nonneg_left hB hC
    _=C*4^k*(n:ℝ)^k:=by rw [mul_pow];ring
    _≤(C*4^k+1)*(n:ℝ)^k:=mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _≤_:=H'.trans_eq hE'

theorem natGridNC_enlarge {d s K K':ℝ}(hd:0<d)(hK:K≤K'){S:Finset ℕ}
    (hS:natGridNC d s K S):natGridNC d s K' S:=by
  intro r hr x hx
  exact (hS r hr x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (hd.trans_le hr).le _)) (by positivity))

theorem tubeGridNC_enlarge {d s K K':ℝ}(hd:0<d)(hK:K≤K'){S:Finset TubeLabel}
    (hS:tubeGridNC d s K S):tubeGridNC d s K' S:=by
  intro r hr x hx
  exact (hS r hr x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (hd.trans_le hr).le _)) (by positivity))

def NatProductConfig.enlarge {n:ℕ}{s τ K K':ℝ}(D:NatProductConfig n s τ K)
    (hK:0<K)(hKK:K≤K'):NatProductConfig n s τ K':=
  { Y:=D.Y, X:=D.X,R:=D.R,Y_box:=D.Y_box,
    Y_pos:=(div_le_div_of_nonneg_left (by positivity [delta_pos n]) hK hKK).trans D.Y_pos,
    Y_nc:=natGridNC_enlarge (delta_pos n) hKK D.Y_nc,
    X_box:=D.X_box,
    X_pos:=fun y hy=>(div_le_div_of_nonneg_left (by positivity [delta_pos n]) hK hKK).trans (D.X_pos y hy),
    X_upper:=fun y hy=>(D.X_upper y hy).trans (mul_le_mul_of_nonneg_right hKK (by positivity [delta_pos n])),
    X_nc:=fun y hy=>natGridNC_enlarge (delta_pos n) hKK (D.X_nc y hy),
    R_pos:=fun y hy x hx=>(div_le_div_of_nonneg_left (by positivity [delta_pos n]) hK hKK).trans (D.R_pos y hy x hx),
    R_upper:=fun y hy x hx=>(D.R_upper y hy x hx).trans (mul_le_mul_of_nonneg_right hKK (by positivity [delta_pos n])),
    R_nc:=fun y hy x hx=>tubeGridNC_enlarge (delta_pos n) hKK (D.R_nc y hy x hx),
    R_box:=D.R_box,R_residual:=D.R_residual }

/-- Closed, unconditional A.1–A.6 reduction in the exact natural-index
format of the existing actual OS29 A.7 theorem. Input loss is η at the
midpoint scale; any output ε≥110η absorbs every finite loss. -/
theorem actual_A1_nat_reduction {s t C η ε:ℝ}
    (hs:0<s)(hs1:s<1)(hst:s<t)(ht2:t≤2)(hC:1≤C)(hη:0<η)(hη1:η≤1)(hε:110*η≤ε):
    ∃N:ℕ,∀n≥N,∀D:A1Input n s t ((delta n)^(-η)) C,
      ∃P:NatProductConfig n s (t-s) ((delta n)^(-ε)),
        (P.tubes.card:ℝ)≤(delta n)^(-2*s-ε):=by
  obtain ⟨J,hJ⟩:=exists_nat_gt (C+3)
  let A:ℝ:=64+8*(C+4)+(2*J+1)+6
  have hA:0≤A:=by dsimp [A]; positivity
  obtain ⟨N,hN⟩:=dyadic_poly_eventual hη A hA 1
  refine ⟨N,?_⟩
  intro n hn D
  let K:=(delta n)^(-η)
  have hKp:0<K:=Real.rpow_pos_of_pos (delta_pos n) _
  have hKK:A*((n:ℝ)+3)≤K:=by simpa [K] using hN n hn
  have hNn:0≤(n:ℝ):=by positivity
  have hK:64≤K:=by dsimp [A] at hKK; nlinarith
  have hKC:8*(C+4)≤K:=by dsimp [A] at hKK; nlinarith
  have hKJ:(2*J+1:ℝ)≤K:=by dsimp [A] at hKK; nlinarith
  have hKindex:(6*n+1:ℝ)≤K:=by dsimp [A] at hKK; nlinarith
  have hKbase:K≤(2:ℝ)^n:=delta_inv_pow_le_base n hη1
  have hJbox:(J:ℤ)≤gridBase n:=by
    have h:(J:ℝ)≤(gridBase n:ℝ):=by rw [gridBase_real]; linarith [hKbase]
    exact_mod_cast h
  have hSmall:C*delta n≤1/2:=by
    have h:2*C≤(gridBase n:ℝ):=by rw [gridBase_real]; linarith [hKbase]
    have h':=(mul_le_mul_of_nonneg_right h (delta_pos n).le)
    nlinarith [delta_mul_base n]
  obtain ⟨P,hP⟩:=actual_A1_product n J hs hs1 hst ht2 hC hK hKbase hKindex hKC hSmall hJ.le hJbox hKJ D
  obtain ⟨Q,hQ⟩:=realProduct_to_nat P
  have hLoss:K^110≤(delta n)^(-ε):=by
    dsimp [K]
    rw [delta_rpow_nat_pow]
    apply Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n)
    norm_num; linarith
  let R:=Q.enlarge (show 0<K^110 by positivity) hLoss
  refine ⟨R,?_⟩
  calc
    _ = (Q.tubes.card:ℝ):=rfl
    _ ≤ (P.tubes.card:ℝ):=by exact_mod_cast Finset.card_le_card hQ
    _ ≤ K^110*((delta n)^(-s))^2:=hP
    _ ≤ (delta n)^(-ε)*((delta n)^(-s))^2:=mul_le_mul_of_nonneg_right hLoss (by positivity)
    _ = _:=by rw [delta_rpow_nat_pow,←Real.rpow_add (delta_pos n)]; congr 1; ring

end
end R532.OS29
