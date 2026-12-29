module
public import R532.ActualOS23FixedRatio

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem os23_delta_depth_compare {m n:ℕ}{a b:ℝ}(h:a*(n:ℝ)≤b*(m:ℝ)):
    (delta n)^(-a)≤(delta m)^(-b):=by
  rw [delta_rpow,delta_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using h)

theorem os23_block_arithmetic (m j l:ℕ)(v κ ζ:ℝ):
    let K:ℝ:=(delta m)^(-κ)
    let Λ:ℝ:=(delta m)^(-ζ)
    let B:ℕ:=3+11*j+77+18*l
    (((delta m)^(-v))/(K^B*Λ^2))^j/((3/delta m)^l*K^3)=
       (1/(3:ℝ)^l)*(delta m)^(-(v*(j:ℝ)-(l:ℝ)-κ*(B*j+3:ℕ)-2*ζ*j)):=by
  intro K Λ B
  have hδ:=delta_pos m
  have hK:0<K:=Real.rpow_pos_of_pos hδ _
  have hΛ:0<Λ:=Real.rpow_pos_of_pos hδ _
  have hKB:K^B=(delta m)^(-κ*(B:ℝ)):=delta_rpow_nat_pow m B (-κ)
  have hK3:K^3=(delta m)^(-κ*3):=by simpa using delta_rpow_nat_pow m 3 (-κ)
  have hΛ2:Λ^2=(delta m)^(-ζ*2):=by simpa using delta_rpow_nat_pow m 2 (-ζ)
  rw [hKB,hK3,hΛ2,←Real.rpow_add hδ,←Real.rpow_sub hδ,delta_rpow_nat_pow]
  have h3:(3/delta m)^l=(3:ℝ)^l*(delta m)^(-(l:ℝ)):=by
    rw [div_pow,Real.rpow_neg hδ.le,Real.rpow_natCast,div_eq_mul_inv]
  rw [h3,mul_assoc,←Real.rpow_add hδ]
  rw [←div_div,div_right_comm,←Real.rpow_sub hδ]
  push_cast
  have he: -(↑j*v)+↑j*κ*↑B+↑j*ζ*2+κ*3+↑l=-(v*↑j-↑l-κ*(↑B*↑j+3)-2*ζ*↑j):=by ring
  rw [show (-v-(-κ*(B:ℝ)+ -ζ*2))*(j:ℝ)-(-((l:ℕ):ℝ)+ -κ*3)= -(v*(j:ℝ)-(l:ℝ)-κ*((B:ℝ)*j+3)-2*ζ*j) by ring]
  ring

theorem os23_choose_parameters {ε e:ℝ}(hε:0<ε)(he:0<e):
    ∃ ζ>0,ζ≤e/4∧ζ≤ε/16 ∧
    ∃ l:ℕ,1≤ζ*l ∧
    ∃ j:ℕ,1≤j ∧ (l:ℝ)+2≤ε*j/4 ∧
    ∃ κ>0,κ≤1∧
      κ*(4+12*j+21:ℕ)+ζ≤e ∧
      κ*(3+11*j+37:ℕ)+ζ≤e ∧
      κ*((3+11*j+77+18*l)*j+3:ℕ)≤ε*j/8:=by
  let ζ:=min (e/4) (ε/16)
  have hζ:0<ζ:=lt_min (by positivity) (by positivity)
  have hζe:ζ≤e/4:=min_le_left _ _
  have hζε:ζ≤ε/16:=min_le_right _ _
  obtain ⟨l,hl⟩:=exists_nat_gt (1/ζ)
  have hl':1≤ζ*(l:ℝ):=by
    have hh:1<(l:ℝ)*ζ:=(div_lt_iff₀ hζ).1 hl
    linarith
  obtain ⟨j,hj⟩:=exists_nat_gt (max 1 ((4*((l:ℝ)+2))/ε))
  have hjp:1≤j:=by exact_mod_cast ((le_max_left _ _).trans hj.le : (1:ℝ)≤j)
  have hjε:((l:ℝ)+2)≤ε*j/4:=by
    have hh:4*((l:ℝ)+2)<(j:ℝ)*ε:=(div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hj)
    linarith
  let A:ℝ:=((4+12*j+21)+(3+11*j+37)+1:ℕ)
  let B:ℝ:=((3+11*j+77+18*l)*j+3:ℕ)
  let κ:=min 1 (min (e/(4*A)) (ε*j/(8*B)))
  have hA:0<A:=by dsimp [A];positivity
  have hB:0<B:=by dsimp [B];positivity
  have hj':0<(j:ℝ):=by exact_mod_cast (show 0<j by omega)
  have hκ:0<κ:=lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hκ1:κ≤1:=min_le_left _ _
  have hκa:κ≤e/(4*A):=(min_le_right _ _).trans (min_le_left _ _)
  have hκb:κ≤ε*j/(8*B):=(min_le_right _ _).trans (min_le_right _ _)
  have hAκ:κ*A≤e/4:=by
    have hh:κ*(4*A)≤e:=(le_div_iff₀ (by positivity)).1 hκa
    linarith
  have hBκ:κ*B≤ε*j/8:=by
    have hh:κ*(8*B)≤ε*j:=(le_div_iff₀ (by positivity)).1 hκb
    linarith
  refine ⟨ζ,hζ,hζe,hζε,l,hl',j,hjp,hjε,κ,hκ,hκ1,?_,?_,hBκ⟩
  · have hh:((4+12*j+21:ℕ):ℝ)≤A:=by dsimp [A];push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    linarith [mul_le_mul_of_nonneg_left hh hκ.le]
  · have hh:((3+11*j+37:ℕ):ℝ)≤A:=by dsimp [A];push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    linarith [mul_le_mul_of_nonneg_left hh hκ.le]

end
end R532.OS29
