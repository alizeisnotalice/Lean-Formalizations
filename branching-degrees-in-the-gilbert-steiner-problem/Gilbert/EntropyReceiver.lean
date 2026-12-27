module

public import Gilbert.Equiangular

/-! ## Gilbert.TransverseSum -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.Levels
/-- A dimension-free dyadic Hardy kernel estimate. Real power constants retained. -/
theorem dyadic_sum_power {θ : ℝ} (θp : 0<θ) (n : ℕ) (x : ℝ) (xp : 0<x) :
    ((ladder n x).map (fun r => r^θ)).sum ≤ x^θ/(1-(1/2:ℝ)^θ) := by
  let h := (1/2:ℝ)^θ
  have h1 : h<1 := Real.rpow_lt_one (by norm_num) (by norm_num) θp
  have scale : (x/2)^θ=x^θ*h := by
    rw [show x/2=x*(1/2) by ring,Real.mul_rpow xp.le (by norm_num)]
  induction n generalizing x with
  | zero => exact div_nonneg (Real.rpow_nonneg xp.le _) (sub_nonneg.mpr h1.le)
  | succ n ih =>
    have prev := ih (x/2) (by positivity) (by rw [show x/2/2=x/2*(1/2) by ring,Real.mul_rpow (by positivity) (by norm_num)])
    change x^θ+_ ≤ _
    apply (add_le_add_right prev _).trans
    rw [scale]
    apply le_of_eq
    change x^θ+(x^θ*h)/(1-h)=x^θ/(1-h)
    field_simp [show 1-h≠0 by linarith]; ring

/-- Tail bound independent of how many scales are present or where the cutoff falls. -/
theorem dyadic_small {θ : ℝ} (θp : 0<θ) (n : ℕ) (x Y : ℝ) (xp : 0<x) (YP : 0<Y) :
    ((ladder n x).map (fun r => if r≤Y then r^θ else 0)).sum ≤ Y^θ/(1-(1/2:ℝ)^θ) := by
  have D : 0<1-(1/2:ℝ)^θ := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) θp)
  induction n generalizing x with
  | zero => exact div_nonneg (Real.rpow_nonneg YP.le _) D.le
  | succ n ih =>
    by_cases le : x≤Y
    · apply (sum_cmp _ _ (fun r => r^θ) (fun r hr => by
        split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 r hr).le _)).trans
      apply (dyadic_sum_power θp _ _ xp).trans
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow xp.le le θp.le) D.le
    · simp only [ladder,List.map_cons,List.sum_cons,if_neg le,zero_add]
      exact ih (x/2) (by positivity)

/-- Truncated inverse dyadic powers, for the large-mass side after splitting at Y/K. -/
theorem dyadic_large {θ : ℝ} (θp : 0<θ) (n : ℕ) (x Y : ℝ) (xp : 0<x) (YP : 0<Y) :
    ((ladder n x).map (fun r => if Y<r then r^(-θ) else 0)).sum ≤ Y^(-θ)/(1-(1/2:ℝ)^θ) := by
  let h := (1/2:ℝ)^θ
  have hp : 0<h := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : h<1 := Real.rpow_lt_one (by norm_num) (by norm_num) θp
  have ID : ∀ r:ℝ, 0<r → (r/2)^(-θ)*h=r^(-θ) := by
    intro r rp
    rw [show r/2=r*(1/2) by ring,Real.mul_rpow rp.le (by norm_num),Real.rpow_neg (by norm_num : 0≤(1/2:ℝ))]
    change r^(-θ)*h⁻¹*h=r^(-θ)
    field_simp
  -- If the first term is retained, we have a geometric residual credit.
  have strong : ∀ n x, 0<x → Y<x →
      ((ladder n x).map (fun r => if Y<r then r^(-θ) else 0)).sum ≤
        (Y^(-θ)-h*x^(-θ))/(1-h) := by
    intro m; induction m with
    | zero =>
      intro t tp yt
      have a := Real.rpow_le_rpow_of_nonpos YP yt.le (show -θ≤0 by linarith)
      have hmul := mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg tp.le (-θ))
      change 0 ≤ _
      exact div_nonneg (by linarith) (by linarith)
    | succ m ih =>
      intro t tp yt
      simp only [ladder,List.map_cons,List.sum_cons,if_pos yt]
      by_cases yt2 : Y<t/2
      · have q := ih (t/2) (by positivity) yt2
        apply (add_le_add_right q _).trans
        apply le_of_eq
        have id := ID t tp
        field_simp [show 1-h≠0 by linarith] <;> nlinarith only [id]
      · have skip : ((ladder m (t/2)).map (fun r => if Y<r then r^(-θ) else 0)).sum=0 := by
          have upper (j : ℕ) (z : ℝ) (zp : 0<z) : ∀ r∈ladder j z,r≤z := by
            induction j generalizing z with
            | zero => simp [ladder]
            | succ j hj =>
              intro r hr
              rcases List.mem_cons.mp hr with rfl|hr
              · exact le_rfl
              · exact (hj _ (by positivity) _ hr).trans (by linarith)
          apply List.sum_eq_zero
          intro a ha; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
          exact if_neg (not_lt.mpr ((upper _ _ (by positivity) _ hr).trans (not_lt.mp yt2)))
        rw [skip,add_zero,le_div_iff₀ (sub_pos.mpr h1)]
        have val := Real.rpow_le_rpow_of_nonpos YP yt.le (show -θ≤0 by linarith)
        linarith
  by_cases yx : Y<x
  · apply (strong n x xp yx).trans
    exact div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg hp.le (Real.rpow_nonneg xp.le _))) (sub_nonneg.mpr h1.le)
  · have skip : ((ladder n x).map (fun r => if Y<r then r^(-θ) else 0)).sum=0 := by
      induction n generalizing x with
      | zero => rfl
      | succ n hn =>
        simp only [ladder,List.map_cons,List.sum_cons,if_neg yx,zero_add]
        exact hn _ (by positivity) (by linarith)
    rw [skip]; exact div_nonneg (Real.rpow_nonneg YP.le _) (sub_nonneg.mpr h1.le)
end GS.Levels

end
end

/-! ## Gilbert.CountingSum -/

@[expose] public section
noncomputable section
namespace GS.Levels
/-- Square-root part of the simultaneous signed-sum receiver. Absence of
positive small counts is used explicitly; no number-of-levels factor appears. -/
theorem sqrt_receiver {p x Y s₀:ℝ} (hp : 1/2<p) (xp : 0<x) (yp : 0<Y) (sp : 0<s₀)
    (n : ℕ) (s : ℝ→ℝ) (size : ∀ r∈ladder n x,s r=0 ∨ s₀≤ s r)
    (budget : ∀ r∈ladder n x, r*s r≤Y) :
    ((ladder n x).map (fun r => r^p*Real.sqrt (s r))).sum ≤
    Y^p*s₀^(-(p-1/2))/(1-(1/2:ℝ)^(p-1/2)) := by
  let θ := p-1/2
  have tp : 0<θ := by dsimp [θ]; linarith
  let f := fun r : ℝ => if r≤Y/s₀ then r^θ else 0
  have point (r : ℝ) (hr : r∈ladder n x) : r^p*Real.sqrt (s r) ≤ Real.sqrt Y*f r := by
    have rp := positive_levels _ (ladder_admissible n x xp).1 _ hr
    by_cases zero : s r=0
    · have z : 0≤f r := by dsimp only [f]; split_ifs; exact Real.rpow_nonneg rp.le _; exact le_rfl
      simpa only [zero,Real.sqrt_zero,mul_zero] using mul_nonneg (Real.sqrt_nonneg Y) z
    · have ss := (size r hr).resolve_left zero
      have spos := sp.trans_le ss
      have cut : r ≤ Y/s₀ := (le_div_iff₀ sp).mpr ((mul_le_mul_of_nonneg_left ss rp.le).trans (budget r hr))
      have pack := Real.sqrt_le_sqrt (budget r hr)
      rw [Real.sqrt_mul rp.le] at pack
      have ex : r^p=r^θ * Real.sqrt r := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_add rp]
        congr 1; dsimp only [θ]; ring
      dsimp only [f]; rw [if_pos cut,ex,mul_assoc,mul_comm (Real.sqrt Y)]
      exact mul_le_mul_of_nonneg_left pack (Real.rpow_nonneg rp.le _)
  apply (sum_cmp _ _ _ point).trans
  rw [sum_scal]
  have dy := dyadic_small tp n x (Y/s₀) xp (div_pos yp sp)
  apply (mul_le_mul_of_nonneg_left dy (Real.sqrt_nonneg Y)).trans
  apply le_of_eq
  dsimp only [f] at *
  rw [Real.div_rpow yp.le sp.le,Real.rpow_neg sp.le,Real.sqrt_eq_rpow]
  have val : Y^(1/2:ℝ)*Y^θ=Y^p := by
    rw [←Real.rpow_add yp]; congr 1; dsimp [θ]; ring
  rw [←val]; ring

/-- Scalar entropy estimate with explicit constants; the logarithm is
1+log(K/s), with s=0 defined in Lean and killed by the prefactor. -/
theorem entropy_receiver_point {γ K t : ℝ} (g0:0<γ) (g1:γ<1) (Kp:0<K) (t0:0≤t) (tK:t≤K) :
    t*Real.sqrt (1+Real.log (K/t)) ≤ Real.sqrt (1+1/(2*(1-γ)))*K^(1-γ)*t^γ := by
  by_cases Z : t=0
  · simp [Z,Real.zero_rpow g0.ne']
  have tp := lt_of_le_of_ne t0 (Ne.symm Z)
  let α := 1-γ
  have ap : 0<α := by dsimp only [α]; linarith
  let u := K/t
  have up : 0<u := div_pos Kp tp
  have u1 : 1≤u := (one_le_div tp).mpr tK
  have ua : 1≤u^(2*α) := Real.one_le_rpow u1 (by positivity)
  have q := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos up (2*α))
  rw [Real.log_rpow up] at q
  have C : 0≤1+1/(2*α) := by positivity
  have step : 1+Real.log u≤ (1+1/(2*α))*u^(2*α) := by
    have A := (le_div_iff₀ (show 0<2*α by positivity)).mpr (show Real.log u*(2*α)≤ u^(2*α)-1 by linarith)
    have B : (u^(2*α)-1)/(2*α) ≤ u^(2*α)/(2*α) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith only [A.trans B,ua,show (1+1/(2*α))*u^(2*α)=u^(2*α)+u^(2*α)/(2*α) by ring]
  have sq := Real.sqrt_le_sqrt step
  rw [Real.sqrt_mul C,show u^(2*α)=(u^α)^2 by rw [mul_comm (2:ℝ) α,Real.rpow_mul up.le,Real.rpow_two],
    Real.sqrt_sq (Real.rpow_nonneg up.le _)] at sq
  have id : t*u^α=K^α*t^γ := by
    dsimp only [u]; rw [Real.div_rpow Kp.le tp.le]
    have tt : t^γ*t^α=t := by rw [←Real.rpow_add tp,show γ+α=1 by dsimp only [α]; ring,Real.rpow_one]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos tp α)] <;> nlinarith only [tt]
  have bound := mul_le_mul_of_nonneg_left sq t0
  change t*Real.sqrt (1+Real.log u) ≤ Real.sqrt (1+1/(2*α))*K^α*t^γ
  convert bound using 1
  rw [mul_assoc,←id]; ring
end GS.Levels

end
end

/-! ## Gilbert.EntropyReceiver -/

@[expose] public section
noncomputable section
namespace GS.Levels
theorem entropy_receiver {p γ x Y K : ℝ} (pp : 0<p) (pg : p<γ) (g1 : γ<1) (xp : 0<x)
    (yp : 0<Y) (kp : 0<K) (n : ℕ) (s : ℝ→ℝ) (hs : ∀ r∈ladder n x,s r∈Set.Icc (0:ℝ) K)
    (budget : ∀ r∈ladder n x,r*s r≤Y) :
    ((ladder n x).map (fun r => r^p*(s r*Real.sqrt (1+Real.log (K/s r))))).sum ≤
    Real.sqrt (1+1/(2*(1-γ)))*Y^p*K^(1-p)*
      (1/(1-(1/2:ℝ)^p)+1/(1-(1/2:ℝ)^(γ-p))) := by
  classical
  let α := 1-γ
  let θ := γ-p
  let c := Real.sqrt (1+1/(2*α))
  let Z := Y/K
  have ap : 0<α := sub_pos.mpr g1
  have tp : 0<θ := sub_pos.mpr pg
  have cp : 0≤c := Real.sqrt_nonneg _
  have gp : 0<γ := pp.trans pg
  have Zp : 0<Z := div_pos yp kp
  let f := fun r : ℝ => if r≤Z then r^p else 0
  let g := fun r : ℝ => if Z<r then r^(-θ) else 0
  let C := K^α * Y^γ
  have CP : 0≤C := mul_nonneg (Real.rpow_nonneg kp.le _) (Real.rpow_nonneg yp.le _)
  have point (r : ℝ) (hr : r∈ladder n x) :
      r^p*(s r*Real.sqrt (1+Real.log (K/s r))) ≤ c*(K*f r) + c*(C*g r) := by
    have rp := positive_levels _ (ladder_admissible n x xp).1 r hr
    have t0 := (hs r hr).1
    have P := mul_le_mul_of_nonneg_left (entropy_receiver_point gp g1 kp t0 (hs r hr).2) (Real.rpow_nonneg rp.le p)
    apply P.trans
    change r^p*(c*K^α*s r^γ) ≤ _
    by_cases sm : r≤Z
    · dsimp only [f,g]; rw [if_pos sm,if_neg (not_lt.mpr sm),mul_zero,mul_zero,add_zero]
      have Q := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t0 (hs r hr).2 gp.le) (mul_nonneg (Real.rpow_nonneg rp.le p) (mul_nonneg cp (Real.rpow_nonneg kp.le α)))
      have identity : K^α*K^γ=K := by rw [←Real.rpow_add kp,show α+γ=1 by dsimp only [α]; ring,Real.rpow_one]
      calc
        _ ≤ r^p*(c*K^α*K^γ) := by convert Q using 1 <;> ring
        _ = _ := by rw [mul_assoc c,identity]; ring
    · dsimp only [f,g]; rw [if_neg sm,if_pos (lt_of_not_ge sm),mul_zero,mul_zero,zero_add]
      have sr : s r≤Y/r := (le_div_iff₀ rp).mpr (by simpa only [mul_comm] using budget r hr)
      have Q := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t0 sr gp.le) (mul_nonneg (Real.rpow_nonneg rp.le p) (mul_nonneg cp (Real.rpow_nonneg kp.le α)))
      have id : r^(-θ)=r^p/r^γ := by rw [show -θ=p-γ by dsimp only [θ]; ring,Real.rpow_sub rp]
      rw [Real.div_rpow yp.le rp.le] at Q
      rw [id]; dsimp only [C]; convert Q using 1 <;> ring
  apply (sum_cmp _ _ _ point).trans
  rw [List.sum_map_add,sum_scal,sum_scal,sum_scal,sum_scal]
  have small := dyadic_small pp n x Z xp Zp
  have big := dyadic_large tp n x Z xp Zp
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small kp.le) cp
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left big CP) cp
  apply (add_le_add a b).trans
  let U := Y^p*K^(1-p)
  have kz : K*Z^p=U := by
    dsimp only [Z,U]; rw [Real.div_rpow yp.le kp.le,Real.rpow_sub kp,Real.rpow_one]; ring
  have cz : C*Z^(-θ)=U := by
    have id : Y^γ*Y^(-θ)=Y^p := by rw [←Real.rpow_add yp,show γ+ -θ=p by dsimp only [θ];ring]
    have id' : K^α*K^θ=K^(1-p) := by rw [←Real.rpow_add kp,show α+θ=1-p by dsimp only [α,θ];ring]
    dsimp only [C,Z,U]
    rw [Real.div_rpow yp.le kp.le,Real.rpow_neg kp.le,div_inv_eq_mul,←id,←id']; ring
  change c*(K*(Z^p/_))+c*(C*(Z^(-θ)/_)) ≤ c*Y^p*K^(1-p)*_
  rw [←mul_div_assoc K (Z^p),←mul_div_assoc C (Z^(-θ)),kz,cz]
  dsimp only [U,θ,c,α]; exact le_of_eq (by ring)

/-- Both pieces of Lemma 3.2 with explicit constants and *all* sizes and
dimensions, as opposed to an asymptotic choice of s₀,b. -/
theorem transverse_receiver {p γ x Y K q s₀ C : ℝ} (hp:1/2<p) (pg:p<γ) (g1:γ<1)
    (xp:0<x) (yp:0<Y) (kp:0<K) (qp:0<q) (sp:0<s₀) (C0:0≤C)
    (n:ℕ) (s Z:ℝ→ℝ) (range : ∀ r∈ladder n x,s r∈Set.Icc (0:ℝ) K)
    (large : ∀ r∈ladder n x,s r=0 ∨ s₀≤ s r) (budget : ∀ r∈ladder n x,r*s r≤Y)
    (signed : ∀ r∈ladder n x,Z r≤C*(Real.sqrt (s r)+s r*Real.sqrt (1+Real.log (K/s r))/Real.sqrt q)) :
    ((ladder n x).map (fun r => r^p*Z r)).sum ≤
      C*Y^p*(s₀^(-(p-1/2))/(1-(1/2:ℝ)^(p-1/2))+
      (K^(1-p)/Real.sqrt q)*Real.sqrt (1+1/(2*(1-γ)))*(1/(1-(1/2:ℝ)^p)+1/(1-(1/2:ℝ)^(γ-p)))) := by
  classical
  let f := fun r : ℝ => r^p*Real.sqrt (s r)
  let g := fun r : ℝ => r^p*(s r*Real.sqrt (1+Real.log (K/s r)))
  have pt (r : ℝ) (hr : r∈ladder n x) : r^p*Z r ≤ C*f r+(C/Real.sqrt q)*g r := by
    apply (mul_le_mul_of_nonneg_left (signed _ hr) (Real.rpow_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 _ hr).le p)).trans
    dsimp only [f,g]; exact le_of_eq (by ring)
  apply (sum_cmp _ _ _ pt).trans; rw [List.sum_map_add,sum_scal,sum_scal]
  have sq := sqrt_receiver hp xp yp sp n s large budget
  have ent := entropy_receiver (by linarith : 0<p) pg g1 xp yp kp n s range budget
  have bound := add_le_add (mul_le_mul_of_nonneg_left sq C0) (mul_le_mul_of_nonneg_left ent (div_nonneg C0 (Real.sqrt_nonneg q)))
  apply bound.trans; exact le_of_eq (by ring)
end GS.Levels

end
end
