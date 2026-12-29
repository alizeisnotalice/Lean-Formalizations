module
public import R532.CFJLZ36.GeometricReceiver

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual finite-annulus pointwise sum in Proposition 3.6;
the exponent is exactly 1-2/q and the factor A carries 2^(-h/2). -/
theorem interpolation_scale_sum {q d:ℝ}(hq:2<q)(hd:0<d):
    ∃C>0,∀I:Finset ℕ,∀a b:ℕ→ℝ,∀A≥0,
      (∀j,0≤a j)→(∀j,0≤b j)→Monotone b→
      (∀j∈I,a j≤A*(2:ℝ)^((j:ℝ)*d)*b j)→
      (∑j∈I,(2:ℝ)^(-(j:ℝ)*(1-2/q)*d)*a j)≤
          C*(∑j∈I,(a j)^2*(A*b j)^(q-2))^(1/q):=by
  let θ:ℝ:=2/q
  have hq0:0<q:=by linarith
  have hθ:0<θ:=div_pos (by norm_num) hq0
  have hθ1:θ<1:=(div_lt_one hq0).2 hq
  let r:ℝ:=(2:ℝ)^(-θ*d)
  have hr:0<r:=Real.rpow_pos_of_pos (by norm_num) _
  have hr1:r<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) hd)
  obtain ⟨C,hC,hS⟩:=geometric_interpolation_sum hq hr hr1
  refine ⟨C,hC,?_⟩
  intro I a b A hA ha hb hMono h
  let u:=fun j:ℕ=>A*(2:ℝ)^((j:ℝ)*θ*d)*b j
  let w:=fun j:ℕ=>(2:ℝ)^(-(j:ℝ)*(1-θ)*d)*a j
  let E:=∑j∈I,(a j)^2*(A*b j)^(q-2)
  have hE:0≤E:=Finset.sum_nonneg (fun j hj=>mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (mul_nonneg hA (hb j)) _))
  let D:=E^(1/q)
  have hD:0≤D:=Real.rpow_nonneg hE _
  have hDE:D^q=E:=by dsimp [D];rw [←Real.rpow_mul hE,one_div_mul_cancel hq0.ne',Real.rpow_one]
  have hu:∀j,0≤u j:=fun j=>mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _)) (hb j)
  have hw:∀j,0≤w j:=fun j=>mul_nonneg (Real.rpow_nonneg (by norm_num) _) (ha j)
  have hStep:∀i j,i≤j→u i≤r^(j-i)*u j:=by
    intro i j hij
    calc
      _≤A*(2:ℝ)^((i:ℝ)*θ*d)*b j:=mul_le_mul_of_nonneg_left (hMono hij) (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _))
      _=_:=by
        dsimp [u,r]
        rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
        rw [show ((j-i:ℕ):ℝ)=(j:ℝ)-(i:ℝ) by exact Nat.cast_sub hij]
        rw [show (2:ℝ)^(-θ*d*((j:ℝ)-(i:ℝ)))*(A*(2:ℝ)^((j:ℝ)*θ*d)*b j)=
          A*((2:ℝ)^(-θ*d*((j:ℝ)-(i:ℝ)))*(2:ℝ)^((j:ℝ)*θ*d))*b j by ring]
        rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),show -θ*d*((j:ℝ)-(i:ℝ))+(j:ℝ)*θ*d=(i:ℝ)*θ*d by ring]
  have hWu:∀j∈I,w j≤u j:=by
    intro j hj
    dsimp [w,u]
    refine (mul_le_mul_of_nonneg_left (h j hj) (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
    rw [show (2:ℝ)^(-(j:ℝ)*(1-θ)*d)*(A*2^((j:ℝ)*d)*b j)=A*((2:ℝ)^(-(j:ℝ)*(1-θ)*d)*2^((j:ℝ)*d))*b j by ring,
      ←Real.rpow_add (by norm_num:0<(2:ℝ)),show -(j:ℝ)*(1-θ)*d+(j:ℝ)*d=(j:ℝ)*θ*d by ring]
  have hEq:∀j,w j^2*u j^(q-2)=(a j)^2*(A*b j)^(q-2):=by
    intro j;dsimp [w,u]
    rw [show A*(2:ℝ)^((j:ℝ)*θ*d)*b j=(A*b j)*2^((j:ℝ)*θ*d) by ring,
      Real.mul_rpow (mul_nonneg hA (hb j)) (Real.rpow_nonneg (by norm_num) _),
      mul_pow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    rw [show (2:ℝ)^(-(j:ℝ)*(1-θ)*d*(2:ℕ))*(a j)^2*((A*b j)^(q-2)*2^((j:ℝ)*θ*d*(q-2)))=
      (a j)^2*(A*b j)^(q-2)*((2:ℝ)^(-(j:ℝ)*(1-θ)*d*(2:ℕ))*2^((j:ℝ)*θ*d*(q-2))) by ring]
    rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),show -(j:ℝ)*(1-θ)*d*(2:ℕ)+(j:ℝ)*θ*d*(q-2)=0 by dsimp[θ];field_simp;ring,Real.rpow_zero,mul_one]
  have hEn:∀j∈I,w j^2*u j^(q-2)≤D^q:=by
    intro j hj
    rw [hDE,hEq]
    exact Finset.single_le_sum (fun i _=>mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (mul_nonneg hA (hb i)) _)) hj
  exact hS I u w D hD hu hw hStep hWu hEn

end
end R532.CFJLZ36
