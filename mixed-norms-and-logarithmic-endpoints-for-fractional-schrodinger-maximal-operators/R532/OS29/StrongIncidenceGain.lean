module
public import R532.OS29.StrongIncidence

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2200000

/-- Genuine positive exponent gain in the large-multiplicity alternative:
the square incidence bound gains the factor (M δ^s)^((t-s)/4).
All constants retain explicit finite scale dependence. -/
theorem actual_A5_multiplicity_gain (n:ℕ){s t A B C M m:ℝ}
    (hs:0≤s)(hst:s≤t)(ht2:t≤2)(hA:1≤A)(hB:0≤B)(hC:1≤C)(hM:0<M)(hm:0≤m)
    (hx:1≤M*(delta n)^s)(hxup:M*(delta n)^s≤(delta n)^(-2:ℝ))
    (P:Finset GridPoint)(hP0:P.Nonempty)(U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hP:pointNC (delta n) t B P)(hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    (hsub:∀p∈P,rows p⊆U)(hNC:∀p∈P,slopeNC (delta n) s A (rows p))
    (hrow:∀p∈P,m≤(rows p).card∧(rows p).card≤M)
    (hinc:∀p∈P,∀T∈rows p,incidence (delta n) C p T∧|gridX (delta n) T|≤1):
    m^2*(M*(delta n)^s)^((t-s)/4)≤
      (U.card:ℝ)*(A*(8*C)^s*((n+1:ℝ)*B*2^((s+t)/2))+(2*C+1)*(16*C+1))*(M*(delta n)^s):=by
  let d:=delta n
  let x:=M*d^s
  let γ:=(t-s)/4
  let R:=x^(-1/2:ℝ)
  let F:=A*(8*C)^s*((n+1:ℝ)*B*2^((s+t)/2))
  let G:=(2*C+1)*(16*C+1)
  have hd:=delta_pos n
  have hxp:0<x:=(lt_of_lt_of_le zero_lt_one hx)
  have hγ:0≤γ:=by dsimp [γ]; linarith
  have hγ2:γ≤1/2:=by dsimp [γ]; linarith
  have hR:0<R:=Real.rpow_pos_of_pos hxp _
  have hRd:d≤R:=by
    have hh: (d^(-2:ℝ))^(-1/2:ℝ)≤R:=Real.rpow_le_rpow_of_nonpos hxp hxup (by norm_num)
    rw [←Real.rpow_mul hd.le,show (-2:ℝ)*(-1/2)=1 by norm_num,Real.rpow_one] at hh
    exact hh
  have hF:0≤F:=by dsimp [F]; positivity
  have hG:0≤G:=by dsimp [G]; positivity
  have h:=actual_A5_refined n hs hst hA hB hC hM.le hm hRd P hP0 U rows hP hD hsub hNC hrow hinc
  have hE:A*(8*C*d)^s*M*((n+1:ℝ)*B*2^((s+t)/2))*R^((t-s)/2)+G/R≤(F+G)*x^(1-γ):=by
    have h1:A*(8*C*d)^s*M*((n+1:ℝ)*B*2^((s+t)/2))*R^((t-s)/2)=F*x^(1-γ):=by
      rw [Real.mul_rpow (by positivity : 0≤8*C) hd.le]
      dsimp [R,γ]
      rw [←Real.rpow_mul hxp.le,show (-1/2:ℝ)*((t-s)/2)=-( (t-s)/4) by ring]
      have he:x*x^(-((t-s)/4))=x^(1-(t-s)/4):=by nth_rewrite 1 [←Real.rpow_one x]; rw [←Real.rpow_add hxp]; congr 1 <;> ring
      rw [←he]
      dsimp [F,x]
      ring
    have h2:G/R≤G*x^(1-γ):=by
      rw [show G/R=G*x^(1/2:ℝ) by
        dsimp [R]
        rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hxp.le,div_inv_eq_mul]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hG
    rw [h1]
    calc
      _ ≤ F*x^(1-γ)+G*x^(1-γ):=add_le_add_right h2 _
      _ = _:=by ring
  have hh:=h.trans (mul_le_mul_of_nonneg_left hE (show (0:ℝ)≤U.card by positivity))
  calc
    _ ≤ ((U.card:ℝ)*((F+G)*x^(1-γ)))*x^γ:=mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (U.card:ℝ)*(F+G)*(x^(1-γ)*x^γ):=by ring
    _ = _:=by rw [←Real.rpow_add hxp,sub_add_cancel,Real.rpow_one]

end
end R532.OS29
