module
public import R532.CFJLZ36.GeometricSum

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem geometric_inverse_step {u:ℕ→ℝ}{r p:ℝ}(hr:0<r)(hp:0<p)
    {i j:ℕ}(hi:0<u i)(hj:0<u j)(h:u i≤r^(j-i)*u j):
    (u j)^(-p)≤(r^p)^(j-i)*(u i)^(-p):=by
  have H:=Real.rpow_le_rpow_of_nonpos hi h (neg_nonpos.mpr hp.le)
  rw [Real.mul_rpow (pow_nonneg hr.le _) hj.le,
    ←Real.rpow_natCast,←Real.rpow_mul hr.le] at H
  -- Extract the factor by multiplying by the positive reciprocal.
  have hPos:0<r^p:=Real.rpow_pos_of_pos hr _
  have hF:0<(r^p)^(j-i):=pow_pos hPos _
  have h:=mul_le_mul_of_nonneg_left H hF.le
  have hc:(r^p)^(j-i)*r^(((j-i:ℕ):ℝ)* -p)=1:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul hr.le,←Real.rpow_add hr,show p*((j-i:ℕ):ℝ)+((j-i:ℕ):ℝ)* -p=0 by ring,Real.rpow_zero]
  rw [←mul_assoc,hc,one_mul] at h
  exact h

/-- Geometric good/bad summation at the exact interpolation exponent.
The bound is uniform in the finite frequency set. -/
theorem geometric_interpolation_sum {q r:ℝ}(hq:2<q)(hr:0<r)(hr1:r<1):
    ∃C>0,∀I:Finset ℕ,∀u w:ℕ→ℝ,∀D≥0,
      (∀j,0 ≤ u j)→(∀j,0 ≤ w j)→
      (∀i j,i≤j→u i≤r^(j-i)*u j)→
      (∀j∈I,w j≤u j)→
      (∀j∈I,w j^2*u j^(q-2)≤D^q)→∑j∈I,w j≤C*D:=by
  let p:ℝ:=(q-2)/2
  have hp:0<p:=by dsimp [p];linarith
  let a:=r^p
  have ha:0<a:=Real.rpow_pos_of_pos hr _
  have ha1:a<1:=Real.rpow_lt_one hr.le hr1 hp
  let C:=1/(1-r)+1/(1-a)
  have hC:0<C:=add_pos (one_div_pos.mpr (sub_pos.mpr hr1)) (one_div_pos.mpr (sub_pos.mpr ha1))
  refine ⟨C,hC,?_⟩
  intro I u w D hD hu hw hStep hWu hEn
  by_cases h0:D=0
  · rw [h0,mul_zero]
    apply Finset.sum_nonpos
    intro j hj
    by_cases hz:u j=0
    · simpa [hz] using hWu j hj
    · have huj:0<u j:=lt_of_le_of_ne (hu j) (Ne.symm hz)
      have H:=hEn j hj
      rw [h0,Real.zero_rpow (by linarith:q≠0)] at H
      have H':0<u j^(q-2):=Real.rpow_pos_of_pos huj _
      by_contra h
      have h':0<w j:=lt_of_not_ge h
      exact (not_lt_of_ge H) (mul_pos (sq_pos_of_pos h') H')
  · have hD0:0<D:=lt_of_le_of_ne hD (Ne.symm h0)
    let L:=I.filter (fun j=>u j≤D)
    let H:=I.filter (fun j=>D<u j)
    have hL:(∑j∈L,w j)≤D/(1-r):=by
      refine (Finset.sum_le_sum (fun j hj=>hWu j (Finset.mem_filter.mp hj).1)).trans ?_
      exact increasing_geometric_tail hu hr hr1 hD hStep L (fun j hj=>(Finset.mem_filter.mp hj).2)
    let v:=fun j=>D^(q/2)*(u j)^(-p)
    have hv:∀j,0≤v j:=fun j=>mul_nonneg (Real.rpow_nonneg hD _) (Real.rpow_nonneg (hu j) _)
    have hWH:∀j∈H,w j≤v j:=by
      intro j hj
      have huj:0<u j:=hD0.trans (Finset.mem_filter.mp hj).2
      have H':=hEn j (Finset.mem_filter.mp hj).1
      have hU:0<u j^(q-2):=Real.rpow_pos_of_pos huj _
      have hR:w j^2≤D^q/u j^(q-2):=(le_div_iff₀ hU).2 H'
      have he:(v j)^2=D^q/u j^(q-2):=by
        dsimp [v]
        rw [mul_pow,←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul hD,←Real.rpow_mul huj.le,
          show q/2*(2:ℕ)=q by ring,show -p*(2:ℕ)=-(q-2) by dsimp[p];ring,
          Real.rpow_neg huj.le,div_eq_mul_inv]
      rw [←he] at hR
      nlinarith [hw j,hv j]
    have hVS:∀j∈H,v j≤D:=by
      intro j hj
      have huj:D<u j:=(Finset.mem_filter.mp hj).2
      have h:=Real.rpow_le_rpow_of_nonpos hD0 huj.le (neg_nonpos.mpr hp.le)
      dsimp [v]
      calc
        _≤D^(q/2)*D^(-p):=mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hD _)
        _=D:=by rw [←Real.rpow_add hD0,show q/2 + -p=1 by dsimp[p];ring,Real.rpow_one]
    have hVStep:∀i j,i∈H→j∈H→i≤j→v j≤a^(j-i)*v i:=by
      intro i j hi hj hij
      have hi':0<u i:=hD0.trans (Finset.mem_filter.mp hi).2
      have hj':0<u j:=hD0.trans (Finset.mem_filter.mp hj).2
      have H':=geometric_inverse_step hr hp hi' hj' (hStep i j hij)
      dsimp [v,a]
      exact (mul_le_mul_of_nonneg_left H' (Real.rpow_nonneg hD _)).trans_eq (by ring)
    have hH:(∑j∈H,w j)≤D/(1-a):=
      (Finset.sum_le_sum hWH).trans (decreasing_geometric_tail hv ha ha1 hD H hVStep hVS)
    have he:I=L∪H:=by
      ext j
      simp only [L,H,Finset.mem_union,Finset.mem_filter]
      constructor
      · intro hj;rcases le_or_gt (u j) D with hh|hh;exact Or.inl ⟨hj,hh⟩;exact Or.inr ⟨hj,hh⟩
      · rintro (h|h);exact h.1;exact h.1
    have hd:Disjoint L H:=by
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact (not_lt_of_ge (Finset.mem_filter.mp hj).2) (Finset.mem_filter.mp hj').2
    rw [he,Finset.sum_union hd]
    exact (add_le_add hL hH).trans_eq (by dsimp [C];ring)

end
end R532.CFJLZ36
