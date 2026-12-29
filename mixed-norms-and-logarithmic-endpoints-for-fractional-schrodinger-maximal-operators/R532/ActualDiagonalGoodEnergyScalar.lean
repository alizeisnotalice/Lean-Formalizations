module
public import R532.ActualDiagonalPhysicalScale
@[expose] public section
namespace R532
open Set MeasureTheory Finset
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

theorem diagonalGood_energy_scalar {N l a δ α C I J q U:ℝ}
    (hN:0<N)(hl:0<l)(ha:0≤a)(hδ:0≤δ)(hC:0≤C)(hI:0≤I)(hJ:0≤J)(hq:0≤q)(hU:0≤U)
    (hScale:N^(1-α)*l≤2)
    (hE:U^2≤Real.sqrt N*C*(6*Real.sqrt (l*a)*I+32*q^2*l*Real.sqrt (l*δ)*J)):
    U/(N^(α/4)*Real.sqrt l)≤
      Real.sqrt (Real.sqrt 2*C*6)*a^(1/4:ℝ)*Real.sqrt (I/l)+
      Real.sqrt (Real.sqrt 2*C*32*J)*δ^(1/4:ℝ)*q:=by
  have hN' : 0<N^(α/4):=Real.rpow_pos_of_pos hN _
  have hL':0<Real.sqrt l:=Real.sqrt_pos.mpr hl
  let P:=N^(α/4)*Real.sqrt l
  have hP:0<P:=mul_pos hN' hL'
  have hP2:P^2=N^(α/2)*l:=by
    unfold P
    rw[mul_pow,Real.sq_sqrt hl.le,←Real.rpow_natCast,←Real.rpow_mul hN.le]
    congr 1
    ring
  have hF:N^(1/2-α/2)*Real.sqrt l≤Real.sqrt 2:=by
    have he: N^(1/2-α/2)*Real.sqrt l=Real.sqrt (N^(1-α)*l):=by
      rw[Real.sqrt_mul (Real.rpow_nonneg hN.le _),Real.sqrt_eq_rpow (N^(1-α)),←Real.rpow_mul hN.le]
      congr 1;ring
    rw[he]
    exact Real.sqrt_le_sqrt hScale
  have hFactor:Real.sqrt N*Real.sqrt l≤N^(α/2)*Real.sqrt 2:=by
    calc
      _=N^(α/2)*(N^(1/2-α/2)*Real.sqrt l):=by
        rw[Real.sqrt_eq_rpow N,←mul_assoc,←Real.rpow_add hN,show α/2+(1/2-α/2)=1/2 by ring]
      _≤_:=mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg hN.le _)
  have hF':U^2≤P^2*(Real.sqrt 2*C*(6*Real.sqrt a*(I/l)+32*q^2*Real.sqrt δ*J)):=by
    rw[Real.sqrt_mul hl.le,Real.sqrt_mul hl.le] at hE
    apply hE.trans
    rw[hP2]
    calc
      _=(Real.sqrt N*Real.sqrt l)*(C*(6*Real.sqrt a*I+32*q^2*l*Real.sqrt δ*J)):=by ring
      _≤(N^(α/2)*Real.sqrt 2)*(C*(6*Real.sqrt a*I+32*q^2*l*Real.sqrt δ*J)):=mul_le_mul_of_nonneg_right hFactor (by positivity)
      _=_:=by field_simp
  have hX:(U/P)^2≤Real.sqrt 2*C*(6*Real.sqrt a*(I/l)+32*q^2*Real.sqrt δ*J):=by
    rw[div_pow,div_le_iff₀ (sq_pos_of_pos hP)]
    exact hF'.trans_eq (mul_comm _ _)
  have hA:0≤Real.sqrt (Real.sqrt 2*C*6)*a^(1/4:ℝ)*Real.sqrt (I/l):=by positivity
  have hD:0≤Real.sqrt (Real.sqrt 2*C*32*J)*δ^(1/4:ℝ)*q:=by positivity
  have hAA:(Real.sqrt (Real.sqrt 2*C*6)*a^(1/4:ℝ)*Real.sqrt (I/l))^2=
      Real.sqrt 2*C*(6*Real.sqrt a*(I/l)):=by
    rw[mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      ←Real.rpow_natCast,←Real.rpow_mul ha,Real.sqrt_eq_rpow a,show (1/4:ℝ)*(2:ℕ)=1/2 by norm_num]
    ring
  have hDD:(Real.sqrt (Real.sqrt 2*C*32*J)*δ^(1/4:ℝ)*q)^2=
      Real.sqrt 2*C*(32*q^2*Real.sqrt δ*J):=by
    rw[mul_pow,mul_pow,Real.sq_sqrt (by positivity),←Real.rpow_natCast,←Real.rpow_mul hδ,
      Real.sqrt_eq_rpow δ,show (1/4:ℝ)*(2:ℕ)=1/2 by norm_num]
    ring
  change U/P≤_
  nlinarith only[hX,hAA,hDD,hA,hD,show 0≤U/P by positivity,mul_nonneg hA hD]

theorem diagonalGood_card_root {ι:Type*}(S:Finset ι)(I:ι→ℝ)(hI:∀i∈S,0≤I i)
    (hSum:(∑i∈S,I i)≤1):
    ∑i∈S,Real.sqrt (I i)≤Real.sqrt (S.card:ℝ):=by
  have H:=Real.sum_mul_le_sqrt_mul_sqrt S (fun i=>Real.sqrt (I i)) (fun _=>1)
  simp only[mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at H
  have he:(∑i∈S,Real.sqrt (I i)^2)=∑i∈S,I i:=Finset.sum_congr rfl (fun i hi=>Real.sq_sqrt (hI i hi))
  rw[he] at H
  refine H.trans ?_
  have hS':Real.sqrt (∑i∈S,I i)≤1:=(Real.sqrt_le_sqrt hSum).trans_eq Real.sqrt_one
  exact (mul_le_mul_of_nonneg_right hS' (Real.sqrt_nonneg _)).trans_eq (one_mul _)

end
end R532
